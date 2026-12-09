module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Thms
import Silmaril.Languages.Python.Compile.ModuleEntry.Thms
public import Silmaril.Languages.Python.Core.Module.Functions.Thms
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
public import Silmaril.Languages.Python.Core.Text.Thms
import Silmaril.Languages.Python.Core.Text.Slice.Thms
public import Silmaril.Languages.Python.Core.Module.SeededCall.Thms
public import Silmaril.Languages.Python.Core.Module.SeededCall.Observation.Thms
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Identity
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.IntegerBuiltin
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.ListConstruction
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.BoolIdentity

public section

namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Core.Module.SeededCall (CallObservation Delivers Expectation Failure Namespace Raised Value)
open Core.Module.Functions (TopFunction)
open Core.Closure (Function Heap)
open Core.Module (ListHeap ListObject)
open Core.Closure.Executor (Fault labelledIn)

/-- Without a captured dictionary the prepared statement uses exactly the
existing module-and-hook runner. -/
theorem runPreparedClass_uncaptured (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.ClassStatement.Plan) (uncaptured : context.frameBuiltins = none) :
    runPreparedClass space context plan = Core.Closure.Executor.ClassStatement.run context.table
      (callbackSession space context.heap).globals (classStatementBuilder space context) plan
      Core.Closure.Executor.ClassStatement.hookFuel context.heap := by
  simp only [runPreparedClass, uncaptured]

/-- A stopped getter retains the reached heap and only argument receipts. -/
theorem classMethodChain_bindingFailure (space : Namespace) (context : CallContext)
    (read : Attribute) (arguments : List Argument) (failure : ModuleFailure) (calls : List CallEvent) (heap : Heap)
    (stopped : observeClassMethodBinding space context read arguments = (.error failure, calls, heap)) :
    observeClassMethodChain space context read arguments = (⟨.error failure, calls, none⟩, heap) := by
  simp [observeClassMethodChain, stopped]

theorem immediateLambdaReceipt_terminal (classify : Core.Closure.RuntimeError → Failure)
    (terminal : Core.Closure.Result) : immediateLambdaReceipt classify [.complete terminal] = [] := rfl

theorem immediateLambdaReceipt_returned (classify : Core.Closure.RuntimeError → Failure)
    (fn : Function) (returned : Core.Closure.Value) (rest : List Core.Closure.Executor.Event) :
    immediateLambdaReceipt classify (.enter (.function fn) :: .resume (.ok returned) :: rest) =
      [⟨"<lambda>", ⟨.ok (seededValue returned), none⟩⟩] := rfl

/-- A failed live outer lookup prevents lambda preparation, entry,
keyword dictionary allocation and both receipts. -/
theorem observeKeywordCollector_outer_failure (space : Namespace) (context : CallContext)
    (name : String) (display : List Core.Module.Dictionary.Entry) (fn : TopFunction)
    (inputs : List (String × Core.Module.Dictionary.Argument)) (failure : ModuleFailure)
    (lookup : readIndexedReceiver (applyGlobalWrites space context.heap) context name = .error failure) :
    observeKeywordCollector space context (.call name display) fn inputs =
      (⟨.error failure, [], none⟩, context.heap) := by
  simp [observeKeywordCollector, lookup]

/-- Failure to resolve the live helper precedes receiver/index preparation
and cannot allocate the right display or issue a receipt. -/
theorem observeMappingTupleIndex_outer_failure (space : Namespace) (context : CallContext)
    (site : FixedKeywordCollector.Indexed) (failure : ModuleFailure)
    (lookup : readIndexedReceiver (applyGlobalWrites space context.heap) context site.callee = .error failure) :
    observeMappingTupleIndex space context site = (⟨.error failure, [], none⟩, context.heap) := by
  simp [observeMappingTupleIndex, lookup]

/-- A missing enclosing helper stops before the inner callee, actuals, or binder. -/
theorem observeFixedKeywordCollector_outer_failure (space : Namespace) (context : CallContext)
    (helper callee : String) (expected : List Core.Module.TupleDispatch.Element)
    (inputs : Core.Closure.Call.KeywordSpread.Inputs) (failure : ModuleFailure)
    (lookup : readIndexedReceiver (applyGlobalWrites space context.heap) context helper = .error failure) :
    observeFixedKeywordCollector space context ⟨.check helper expected, callee, inputs⟩ =
      (⟨.error failure, [], none⟩, context.heap) := by
  simp [observeFixedKeywordCollector, lookup]

/-- Both loop clients store the same stock text in the same name slot;
Seeded does not perform a call or modify the heap for this atom. -/
theorem seededTupleForOps_assignText {scope : Source.Scope} (context : CallContext)
    (space : Namespace) (binding : TupleFor.Target scope) (value : Core.Text) :
    (seededTupleForOps scope context).perform space (.assignText binding value) =
      .ok (space.bindGlobal binding.val (.text value)) := rfl

/-- The Seeded cursor uses the very same checked append on the live heap
and leaves the namespace bindings (including all aliases) unchanged. -/
theorem seededTupleForOps_appendInt {scope : Source.Scope} (context : CallContext)
    (space : Namespace) (heap : Heap) (receiver : TupleFor.Target scope) (value : Operand scope) :
    (seededTupleForLiveOps scope context).perform (space, heap) (.appendInt receiver value) =
      (tupleForScalar space { context with heap } (fun session => tupleForAppend session receiver value)).map
        (space, ·) := rfl

/-- The Seeded instruction observes the guard at the live frame and
preserves the heap reached while preparing the two operands. -/
theorem effect_listIdentityGuard {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (guard : ListIdentity.Guard scope) :
    effect space context (.listIdentityGuard guard) = observeListIdentityGuard space context guard := rfl

/-- No other assertion is redirected to the checked list-slice runner. -/
theorem effect_listSliceAssertion {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (plan : Core.Closure.ListSlice.Chain) :
    effect (scope := scope) space context (.textAssertion (.assertion (.flatListSliceChain plan) none)) =
      observeListSliceAssertion space context plan := rfl

/-- Dispatch the checked assertion with captured-frame lookup and no call. -/
theorem effect_listTupleAssertion {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (test left right : TextAssertion.Input) :
    effect (scope := scope) space context (.textAssertion (.assertion test (some (.listPairTuple left right)))) =
      observeListTupleAssertion space context test left right := rfl

/-- Reuse the same allocation and ordered stores as Ordinary. Namespace
settlement replays the stores and produces no call observation. -/
theorem effect_residual {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (plan : StarredResidual.Plan) :
    let value := Core.Closure.Value.flatList ⟨context.heap.next, plan.residual.map Core.Module.TupleDispatch.Element.int⟩
    let writes := residualWrites plan value
    let reached := writes.foldl (fun heap (name, value) => heap.writeGlobal name value) (context.heap.allocate value).2
    effect (scope := scope) space context (.starredResidual plan) =
      finishGlobalWrites space (⟨.ok none, [], none⟩, reached) := rfl

/-- The direct-call observation retains the reached heap and the integer
message, rather than normalizing it to an empty assertion payload. -/
theorem observeDirectCall_integerMessage (space : Namespace) (heap : Heap) (argument : Int) :
    let error := Core.Closure.RuntimeError.raisedInstance (.assertionScalar (.int argument))
    observeDirectCall space (.finished heap (.error error)) =
      (.ok ⟨.error (.raised (.runtime error)), none⟩, heap) := rfl

/-- A tuple bounds error from an already authorized direct call keeps its
stock class, message and reached heap. This adds no call admission. -/
theorem observeDirectCall_indexError (space : Namespace) (heap : Heap) (message : Core.Text) :
    let error := Core.Closure.RuntimeError.raisedInstance (.message .indexError message)
    observeDirectCall space (.finished heap (.error error)) =
      (.ok ⟨.error (.raised (.runtime error)), none⟩, heap) := rfl

/-- Leaving the closure-pair profile does not change the previous unpack path. -/
theorem observeTopLevelUnpack_unselected (space : Namespace) (context : CallContext)
    (plan : SequenceUnpack Argument) (unselected : observeClosurePairArgument? space context plan.source = none) :
    observeTopLevelUnpack space context plan = observeUnpack space context plan := by
  simp [observeTopLevelUnpack, unselected]

/-- A failed factory retains its heap and receipts without reading the second
operand, entering a second frame or binding the destination. -/
theorem settleChainedClosure_factoryFault (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (factory : String)
    (operand : Core.Module.Functions.Operand) (error : ModuleFailure) (calls : List CallEvent) (heap : Heap) :
    settleChainedClosure space context destination factory operand (.error error, calls, heap) =
      (⟨.error error, calls, none⟩, heap) := rfl

/-- Failure during operand preparation has no call receipt or heap change. -/
theorem observeChainedClosureStage_operandFault (space : Namespace) (context : CallContext)
    (name : String) (closure : Function) (operand : Core.Module.Functions.Operand) (error : ModuleFailure)
    (failed : readChainedClosureOperand space context operand = .error error) :
    observeChainedClosureStage space context name closure operand = (.error error, [], context.heap) := by
  simp [observeChainedClosureStage, failed]

theorem observePositionalNoneIn_collectorRefusal (space : Namespace) (context : CallContext) (name : String)
    (actuals : List Int) (closure : Function) (values : List Value)
    (resolved : Core.Module.SeededCall.resolveCall (applyGlobalWrites space context.heap) #v[] (.global name)
      ((positionalIntOperands actuals).map lowerCallOperand) = .ok (.function closure, values))
    (collector : positionalNoneCollector context.table (.function closure) = true)
    (refused : prepareDirectCollector? space context closure values = none) :
    observePositionalNoneIn space context name actuals =
      (⟨.error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], none⟩, context.heap) := by
  simp only [observePositionalNoneIn, resolved, collector, ite_true, refused]
  rfl

/-- The accepted branch observes one ordinary invocation. Every outcome is
read from its actual residual state; even prefixes retain their reached heap. -/
theorem observePositionalNoneIn_collector (space : Namespace) (context : CallContext) (name : String)
    (actuals : List Int) (closure : Function) (values : List Value) (invocation : Core.Module.Functions.Invocation)
    (resolved : Core.Module.SeededCall.resolveCall (applyGlobalWrites space context.heap) #v[] (.global name)
      ((positionalIntOperands actuals).map lowerCallOperand) = .ok (.function closure, values))
    (collector : positionalNoneCollector context.table (.function closure) = true)
    (prepared : prepareDirectCollector? space context closure values = some invocation) :
    observePositionalNoneIn space context name actuals =
      settleStarredListIn (reachedArgumentWith name (collectorError space context)
        (invocation.runPrefix context.table context.fuel).2.state) := by
  simp only [observePositionalNoneIn, resolved, collector, ite_true, prepared]

theorem resolvePositionalNoneInputs (space : Namespace) (name : String) (actuals : List Int) :
    Core.Module.SeededCall.resolveCall space #v[] (.global name)
      ((positionalIntOperands actuals).map lowerCallOperand) =
      match space.lookupGlobal name with
      | none => .error (.raised (.runtime (.nameError name)))
      | some callee => .ok (callee, actuals.map Value.int) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.resolvePositionalNoneInputs space name actuals

theorem directCollector_resolve_project {layout : Core.Closure.Layout} (space : Namespace) (heap : Heap)
    (name : String) (closure : Function) (actuals : List Int) (frame : Core.Closure.Frame layout)
    (seeded : (applyGlobalWrites space heap).lookupGlobal name = some (.function closure)) :
    (Core.Module.SeededCall.resolveCall (applyGlobalWrites space heap) #v[] (.global name)
      ((positionalIntOperands actuals).map lowerCallOperand) = .ok (.function closure, actuals.map Value.int)) ∧
    (Core.Closure.Executor.evalCallIn (callbackSession space heap).globals heap frame (.readGlobal name)
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
      .ok (.function closure, actuals.map Core.Closure.Value.int) heap) := by
  constructor
  · simp [resolvePositionalNoneInputs, seeded]
  · have ordinary := Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.collectorLookup_project
      space heap name closure seeded
    have reached := Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.preparePositionalNoneInputs
      (callbackSession space heap) frame name actuals
    simp only [callbackSession] at reached ordinary ⊢
    simpa [ordinary] using reached

theorem prepareDirectCollector_ints (space : Namespace) (context : CallContext) (closure : Function)
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (actuals : List Int) (bound : actuals.length ≤ 3) (published : closure ∈ context.published)
    (notSaved : closure ∉ context.savedPublished) (session : Core.Module.Functions.Session)
    (checked : collectorSession? space context = some session)
    (owned : closure.code.layout.owned = 0) (captures : closure.code.layout.captures = 0)
    (tuple : closure.closureTuple.isNone = true)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (profile : linkedCollectorProfile definition = true) :
    prepareDirectCollector? space context closure (actuals.map Value.int) =
      some (session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.prepareDirectCollector_ints
    space context closure actuals bound published notSaved session checked owned captures tuple resolved profile

/-- A framed collector uses the witnessed captured dictionary, not the
independent Seeded fallback. Reached writes and module globals win first. -/
theorem collectorFrame_lookup (space : Namespace) (context : CallContext) (reached : Heap)
    (object : Core.Module.Dictionary.Object) (entries : List Core.Module.Dictionary.NamespaceEntry) (name : String)
    (captured : context.frameBuiltins = some object) (before : context.heap.namespaceDictionaryEntries? object = some entries)
    (after : reached.namespaceDictionaryEntries? object = some entries) :
    let session := { callbackSession space context.heap with globals := fun key =>
      (collectorFrameRead space context.heap entries key).bind Except.toOption }
    collectorSession? space context = some session ∧
    reached.lookupGlobal session.globals name =
      ((reached.lookupGlobal (fun _ => none) name).orElse fun _ =>
        (collectorFrameRead space reached entries name).bind Except.toOption) ∧
    collectorError space context reached (.nameError name) =
      (if (reached.lookupGlobal (fun _ => none) name).isNone && (collectorFrameRead space reached entries name).isNone
        then .raised (.runtime (.nameError name)) else .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.collectorFrame_lookup
    space context reached object entries name captured before after

/-- A dangling or non-dictionary handle is refused before materialization. -/
theorem collectorFrame_unwitnessed (space : Namespace) (context : CallContext) (closure : Function)
    (actuals : List Value) (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (unwitnessed : context.heap.namespaceDictionaryEntries? object = none) :
    prepareDirectCollector? space context closure actuals = none :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.collectorFrame_unwitnessed
    space context closure actuals object captured unwitnessed

/-- The post-preflight invocation and its observation use the actual
finite projection, including any materialization and reached global writes. -/
theorem directCollectorInvocation_project (space : Namespace) (heap : Core.Closure.Finite.HeapTable)
    (rows : Core.Closure.Finite.Executor.CodeRows) (fuel : Nat) (name : String)
    (closure : Function) (actuals : List Int) :
    let session := callbackSession space heap.project
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let result : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ := .call result (.literal (.function closure))
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) (.ret (.read result))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (session.prepareCall .discard (.literal (.function closure))
      (positionalIntOperands actuals)).runPrefix rows.project fuel
    let settle := fun state => finishGlobalWrites space (settleStarredListIn (reachedArgument name space state))
    (finite.1, finite.2.project, settle finite.2.project) = (ordinary.1, ordinary.2.state, settle ordinary.2.state) :=
  congrArg (fun p => (p.1, p.2, finishGlobalWrites space (settleStarredListIn (reachedArgument name space p.2))))
    (Core.Closure.Finite.Executor.runPrefixWith_project rows (callbackSession space heap.project).globals
      (classBuilder space) fuel _)

/-- Explicit-frame execution uses the same labelled finite prefix and the
same reached outcome classifier as the ordinary interpreter. -/
theorem collectorFrameInvocation_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (sameHeap : session.heap = heap.project)
    (space : Namespace) (context : CallContext) (rows : Core.Closure.Finite.Executor.CodeRows) (fuel : Nat)
    (name : String) (closure : Function) (actuals : List Int) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let target : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ := .call target (.literal (.function closure))
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) (.ret (.read target))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (session.prepareCall .discard (.literal (.function closure))
      (positionalIntOperands actuals)).runPrefix rows.project fuel
    let settle := fun state => finishGlobalWrites space
      (settleStarredListIn (reachedArgumentWith name (collectorError space context) state))
    (finite.1, finite.2.project, settle finite.2.project) = (ordinary.1, ordinary.2.state, settle ordinary.2.state) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.collectorFrameInvocation_project
    session heap sameHeap space context rows fuel name closure actuals

theorem directCollector_bindInts (closure : Function)
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout)
    (heap : Heap) (actuals : List Int) (bound : actuals.length ≤ 3)
    (slot : Fin closure.code.layout.locals) (slots : definition.parameters.slots = [.local slot])
    (collector : definition.collectPositionals = true) (captures : closure.code.layout.captures = 0) :
    let packed := Core.Closure.Dispatch.packPositionals heap (.flat (actuals.map Core.Module.TupleDispatch.Element.int))
    (Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int) heap).map
      (fun entered => (entered.1, entered.2.locals slot)) =
      .ok ((closure.freshFrame packed.2).1, some packed.1) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.directCollector_bindInts
    closure definition heap actuals bound slot slots collector captures

theorem directCollectorTrace_once (space : Namespace) (context : CallContext) (closure : Function)
    (actuals : List Int) (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout) (fuel : Nat)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int)
      context.heap = .ok environment) (allowed : collectorBody definition.body = true) :
    let invocation := (callbackSession space context.heap).prepareCall .discard (.literal (.function closure))
      (positionalIntOperands actuals)
    ∃ tail, (invocation.runPrefix context.table (fuel + 1)).1 = .enter (.function closure) :: tail ∧
      tail.all (fun | .enter _ => false | _ => true) = true :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.directCollectorTrace_once
    space context closure actuals definition environment fuel resolved bound allowed

/-- With the existing checked binder and body, the captured object keeps
its entries through every reached prefix, including cutoff and failure. -/
theorem directCollector_keepsFrameBuiltins (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (closure : Function) (actuals : List Int) (bound : actuals.length ≤ 3)
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout)
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (boundEnvironment : Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int)
      session.heap = .ok environment) (allowed : collectorBody definition.body = true)
    (collector : definition.collectPositionals = true) (captures : closure.code.layout.captures = 0)
    (slot : Fin closure.code.layout.locals) (slots : definition.parameters.slots = [.local slot]) (fuel : Nat)
    (classify : Heap → Core.Closure.RuntimeError → Failure) (object : Core.Module.Dictionary.Object)
    (live : object.address < session.heap.next) :
    let invocation := session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)
    let reached := (invocation.runPrefix table fuel).2.state
    (observeDirectCallWith classify reached).2.namespaceDictionaryEntries? object =
      session.heap.namespaceDictionaryEntries? object :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.directCollector_keepsFrameBuiltins
    session table closure actuals bound definition environment resolved boundEnvironment allowed collector captures
    slot slots fuel classify object live

theorem settleCollector_return (space : Namespace) (name : String) (heap : Heap) (value : Core.Closure.Value) :
    finishGlobalWrites space (settleStarredListIn (reachedArgument name space (.finished heap (.ok value)))) =
      (⟨if isStarredListNone value then .ok none else .error (.raised (.assertionError .empty)),
        [⟨name, ⟨.ok (seededValue value), none⟩⟩], some (applyGlobalWrites space heap).moduleGlobals⟩,
        heap.clearGlobalWrites) := rfl

theorem settleCollector_missingName (space : Namespace) (name missing : String) (heap : Heap)
    (absent : (applyGlobalWrites space heap).lookupGlobal missing = none) :
    finishGlobalWrites space (settleStarredListIn (reachedArgument name space
      (.finished heap (.error (.nameError missing))))) =
      (⟨.error (.raised (.runtime (.nameError missing))),
        [⟨name, ⟨.error (.raised (.runtime (.nameError missing))), none⟩⟩],
        some (applyGlobalWrites space heap).moduleGlobals⟩, heap.clearGlobalWrites) := by
  simp [finishGlobalWrites, settleStarredListIn, reachedArgument, reachedArgumentWith, observeDirectCallWith,
    argumentObservation, callbackError, absent, Except.map, Except.mapError, Except.bind, ModuleFailure.ofCall,
    Effect.reachedNamespace]

/-- Framed settlement uses the classifier at the reached heap. In
particular a projection failure is not reinterpreted as a Python miss. -/
theorem settleCollectorFrame_name (space : Namespace) (context : CallContext) (name missing : String) (heap : Heap) :
    let failure := collectorError space context heap (.nameError missing)
    finishGlobalWrites space (settleStarredListIn (reachedArgumentWith name (collectorError space context)
      (.finished heap (.error (.nameError missing))))) =
      (⟨.error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], some (applyGlobalWrites space heap).moduleGlobals⟩,
        heap.clearGlobalWrites) := rfl

theorem settleCollector_fault (space : Namespace) (name : String) (heap : Heap)
    (stack : Core.Closure.Executor.Stack) (fault : Core.Closure.Executor.Fault) :
    finishGlobalWrites space (settleStarredListIn (reachedArgument name space (.faulted heap stack fault))) =
      (⟨.error (.directCallFault fault), [], some (applyGlobalWrites space heap).moduleGlobals⟩,
        heap.clearGlobalWrites) := rfl

theorem callbackSession_stockLen (space : Namespace) (heap : Heap) (name : String)
    (binding : space.lookupGlobal name = some (.builtin .len)) :
    (callbackSession space heap).globals name = some (.stockBuiltin .len) := by
  simp [callbackSession, binding, ordinaryValue?]

/-- With the same reached tuple descriptor, Seeded's existing native call
and the linked operand use the same stock payload and witness check. -/
theorem invokeDescriptor_tupleLen (heap : Heap) (tuple : Core.Module.TupleDispatch.Object) :
    invokeDescriptor heap (.builtin .len) [.tupleObject tuple] =
      (⟨observeNativeValue (Core.Closure.Executor.invokeTupleLen heap (.stockBuiltin .len) [.tupleObject tuple]),
        none⟩, heap) := rfl

theorem legacyNumericIsinstanceSeed_float (placement : SeedPlacement) :
    (legacyNumericIsinstanceSeed placement).lookupGlobal "float" = some (.builtin .float) := by
  cases placement <;> rfl

theorem legacyNumericIsinstanceSeed_assertTrue (placement : SeedPlacement) :
    (legacyNumericIsinstanceSeed placement).lookupGlobal "___assertTrue" = some (.helper .assertTrue) := by
  cases placement <;> rfl

/-- Observe the exact stock instance result before the helper settles. The
class is the descriptor read from the live namespace, including any shadow. -/
theorem observeNestedCallIn_instance {space : Namespace} {context : CallContext}
    {outer inner className : String} {operand : Core.Module.Functions.Operand}
    {value : Value} {kind : Core.Module.SeededCall.Builtin} {result : Bool}
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (evaluated : (lowerCallOperand operand).eval space #v[] = .ok value)
    (classBinding : space.lookupGlobal className = some (.builtin kind))
    (tested : Core.Module.SeededCall.invoke (.builtin .isinstance) [value, .builtin kind] =
      .ok (.bool result)) :
    observeNestedCallIn space context .discard outer [.call inner [operand, .readGlobal className]] =
      (⟨if result then .ok none else .error (.raised (.assertionError (.boolean false))),
        [⟨inner, ⟨.ok (.bool result), none⟩⟩,
         ⟨outer, ⟨if result then .ok .none else .error (.raised (.assertionError (.boolean false))), none⟩⟩], none⟩,
        context.heap) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeNestedCallIn_instance
    helper probe evaluated classBinding tested

/-- Invoke both live descriptors, recording the Boolean before the assertion helper result. -/
theorem observeNestedCallIn_intInstance {space : Namespace} {context : CallContext}
    {outer inner className : String} (value : Int)
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (classBinding : space.lookupGlobal className = some (.builtin .int)) :
    observeNestedCallIn space context .discard outer
      [.call inner [.literal (.int value), .readGlobal className]] =
      (⟨.ok none, [⟨inner, ⟨.ok (.bool true), none⟩⟩, ⟨outer, ⟨.ok .none, none⟩⟩], none⟩, context.heap) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeNestedCallIn_intInstance
    value helper probe classBinding

/-- With the ambient frame, failed inner preparation records the failure and skips the
outer invocation, including when its saved value is noncallable. -/
theorem observeNestedCallIn_innerPreparationError {space : Namespace} {context : CallContext}
    {outer inner : String} {operands : List Core.Module.Functions.Operand} {callee : Value} {error : Failure}
    (outerFound : space.lookupGlobal outer = some callee)
    (ambient : context.frameBuiltins = none)
    (failed : Core.Module.SeededCall.resolveCall space #v[] (.global inner) (operands.map lowerCallOperand) =
      .error error) :
    observeNestedCallIn space context .discard outer [.call inner operands] =
      (⟨.error (.ofCall error), [⟨inner, ⟨.error error, none⟩⟩], none⟩, context.heap) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeNestedCallIn_innerPreparationError
    outerFound ambient failed

theorem evalDictionaryGet_agrees (space : Namespace) (heap : Heap)
    (globals : Core.Closure.Executor.GlobalLookup) (test : Core.Module.Dictionary.Get)
    (same : (fun name => (space.lookupGlobal name).map Value.dictionaryRead) =
      fun name => (globals name).map Core.Closure.Value.dictionaryRead) :
    evalDictionaryGet space heap test =
      ((Core.Closure.evalDictionaryGet heap globals test).map seededValue).mapError (fun
        | .defined error => .raised (.runtime error)
        | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.evalDictionaryGet_agrees space heap globals test same

theorem intDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Closure.IntDivModOp) (numerator divisor : Int) :
    (lowerCallOperand (.intDivMod op numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intDivMod op numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.intDivMod_operand_agrees
    space globals heap frame op numerator divisor

theorem intTrueDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (numerator divisor : Int) :
    (lowerCallOperand (.intTrueDiv numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intTrueDiv numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.intTrueDiv_operand_agrees
    space globals heap frame numerator divisor

theorem floatDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDivMod op operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDivMod op operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.floatDivMod_operand_agrees
    space globals heap frame op operands

theorem floatDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDiv operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDiv operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.floatDiv_operand_agrees
    space globals heap frame operands

theorem mixedAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.mixedAdd integer floating)).eval space #v[] =
      (((Core.Module.Functions.Operand.mixedAdd integer floating).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.mixedAdd_operand_agrees
    space globals heap frame integer floating

theorem floatAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (left right : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.floatAdd left right)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatAdd left right).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.floatAdd_operand_agrees
    space globals heap frame left right

theorem floatSub_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatSub operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatSub operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.floatSub_operand_agrees
    space globals heap frame operands

theorem floatMul_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatMul operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatMul operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.floatMul_operand_agrees
    space globals heap frame operands

theorem observeArguments_iff {space : Namespace} {arguments : List Argument}
    {values : Except Failure (List Value)} {calls : List CallEvent} :
    observeArguments space arguments = (values, calls) ↔ EvaluatesArguments space arguments values calls :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeArguments_iff

theorem observeNestedCall_missing {space : Namespace} {destination : Core.Module.Functions.Destination}
    {name : String} {arguments : List Argument} (missing : space.lookupGlobal name = none) :
    observeNestedCall space destination name arguments = ⟨.error (.raised (.runtime (.nameError name))), [], none⟩ :=
  by simp [observeNestedCall, missing]

theorem observeNestedCall_failedArguments {space : Namespace} {destination : Core.Module.Functions.Destination}
    {name : String} {callee : Value} {arguments : List Argument} {error : Failure} {calls : List CallEvent}
    (found : space.lookupGlobal name = some callee)
    (failed : EvaluatesArguments space arguments (.error error) calls) :
    observeNestedCall space destination name arguments = ⟨.error (.ofCall error), calls, none⟩ :=
  by simp [observeNestedCall, found, observeArguments_iff.mpr failed]

theorem run_preserves_builtins {source : Source.Module} (space : Namespace) (compiled : Compiled source)
    (heap : Heap := .empty) (fuel : Nat := 1000) (lists : ListHeap := .empty) :
    (run space compiled heap fuel lists).residual.builtins = space.builtins :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.preserves_builtins
    space compiled.instructions { table := compiled.table, heap, fuel } lists

/-- The comparison profile gives identical values and defined failures when
both runners observe the same globals. -/
theorem evaluateScalar_comparable {scope : Source.Scope} (space : Namespace)
    (session : Core.Module.Functions.Session)
    (reads : ∀ name, space.lookupGlobal name = (session.globals name).map seededValue)
    (operand : Operand scope) (admitted : operand.comparable = true) :
    evaluateScalar space true operand = ((Run.evaluate session operand).map seededValue).mapError scalarFailure :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Identity.evaluateScalar_agrees
    space session reads operand admitted

theorem evaluate_singletonResult {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (operand : Operand scope) (certified : operand.singletonResult = true) (value : Core.Closure.Value)
    (evaluated : Run.evaluate session operand = .ok value) :
    ∃ exact, (Run.scalar? value).bind Core.Module.Value.singleton? = some exact :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Identity.evaluate_singletonResult
    session operand certified value evaluated

theorem evaluateScalar_identityContext {scope : Source.Scope} (space : Namespace)
    (left : Operand scope) (links : List (Core.Module.IdentityOperator × Operand scope)) :
    evaluateScalar space false (.identityChain left links) = evaluateScalar space true (.identityChain left links) := by
  rw [evaluateScalar, evaluateScalar]

theorem run_identityAssertion {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (left : Operand scope) (links : List (Core.Module.IdentityOperator × Operand scope)) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.scalar (.assertion (.identityChain left links)) :: rest) =
      match (assertOperand space (.identityChain left links) true context.heap).binding with
      | .ok _ => runInstructionsIn space context rest
      | .error error => ⟨space, .error error, [], context.heap, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Identity.run_identityAssertion space context left links rest

theorem evaluateScalar_conditionalResult {scope : Source.Scope} (space : Namespace)
    (equalityOperand : Bool) (operand : ModuleEntry.Operand scope) :
    evaluateScalar space equalityOperand operand.conditionalResult =
      match operand with
      | .boolean value => .ok (.bool value)
      | other => evaluateScalar space equalityOperand other := by
  cases operand with
  | boolean value => cases value <;> simp [Operand.conditionalResult, Operand.booleanResult, evaluateScalar] <;> rfl
  | _ => rfl

theorem evaluateScalar_booleanResult {scope : Source.Scope} (space : Namespace)
    (equalityOperand value : Bool) :
    evaluateScalar space equalityOperand (ModuleEntry.Operand.booleanResult (scope := scope) value) =
      .ok (.bool value) :=
  evaluateScalar_conditionalResult space equalityOperand (.boolean value)

theorem evaluateScalar_scalarResult {scope : Source.Scope} (space : Namespace) (equalityOperand : Bool)
    (value : Core.Module.Value) :
    evaluateScalar space equalityOperand (ModuleEntry.Operand.scalarResult (scope := scope) value) =
      .ok (seededValue (Run.embed value)) := by
  cases value with
  | int value => simp [Operand.scalarResult, evaluateScalar, lowerScalarOperand]; rfl
  | bool value => exact evaluateScalar_booleanResult space equalityOperand value
  | none => simp [Operand.scalarResult, evaluateScalar, lowerScalarOperand]; rfl

/-- A certified Boolean selection evaluates to the same tagged scalar in
both runners, independently of their incoming namespaces. -/
theorem evaluate_checkedBooleanOp {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (space : Namespace) (context : Bool) {operator : Source.BooleanOperator} {operands : List Source.Expr}
    {value : Core.Module.Value} (checked : checkedBooleanOp? operator operands = some value) :
    (lowerOperand scope (.booleanOp operator operands)).map
        (fun operand => Run.evaluate session operand.val) = .ok (.ok (Run.embed value)) ∧
      (lowerOperand scope (.booleanOp operator operands)).map
        (fun operand => evaluateScalar space context operand.val) = .ok (.ok (seededValue (Run.embed value))) := by
  rw [lower_checkedBooleanOp checked]
  simp [Except.map, Run.evaluate_scalarResult, evaluateScalar_scalarResult]

theorem evaluate_closedSequenceComparison {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (space : Namespace) (context : Bool) {left right : Source.Expr} {operator : Source.Comparison}
    {value : Bool} (checked : closedSequenceComparison? left operator right = some value) :
    (lowerOperand scope (.comparison left [(operator, right)])).map
        (fun operand => Run.evaluate session operand.val) = .ok (.ok (.bool value)) ∧
      (lowerOperand scope (.comparison left [(operator, right)])).map
        (fun operand => evaluateScalar space context operand.val) = .ok (.ok (.bool value)) := by
  rw [lower_closedSequenceComparison checked]
  simp only [Except.map, Except.ok.injEq]
  exact ⟨Run.evaluate_scalarResult session (.bool value), evaluateScalar_booleanResult space context value⟩

theorem literalBooleanEquality_call_agrees {scope : Source.Scope}
    (space : Namespace) (context left right : Bool) :
    let operand : Operand scope := .binary .equal (.boolean left) (.boolean right)
    (callOperand? operand).map (fun value => (lowerCallOperand value).eval space #v[]) =
      some (evaluateScalar space context operand) := by
  simp only [evaluateScalar]
  cases left <;> cases right <;> rfl

theorem evaluateScalar_notEqual {scope : Source.Scope} (space : Namespace) (context : Bool)
    (left right : ModuleEntry.Operand scope) :
    evaluateScalar space context (.binary .notEqual left right) = (do
      let first ← evaluateScalar space true left
      let second ← evaluateScalar space true right
      let some first := scalar? first | throw .unsupported
      let some second := scalar? second | throw .unsupported
      return .bool (!first.equal second)) := by rw [evaluateScalar]; rfl

theorem effect_scalarResultAssign {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name : Source.Name) (reference : ModuleEntry.GlobalReference scope name) (value : Core.Module.Value) :
    effect space context (.scalar (.assign name reference (.scalarResult value))) =
      (⟨.ok (some (name, seededValue (Run.embed value))), [], none⟩, context.heap) := by
  simp only [effect, scalarBinding, evaluateScalar_scalarResult]
  rfl

theorem truth_scalar {value : Core.Module.Value} (heap : Heap := .empty) : truth (seededValue (Run.embed value)) heap = value.truth := by
  cases value <;> rfl

theorem assertOperand_scalarResult {scope : Source.Scope} (space : Namespace) (value : Core.Module.Value)
    (expected : Bool) (heap : Heap := .empty) :
    assertOperand space (ModuleEntry.Operand.scalarResult (scope := scope) value) expected heap =
      ⟨if value.truth = expected then .ok none else .error (.raised (.assertionError .empty)), [], none⟩ := by
  simp only [assertOperand, evaluateScalar_scalarResult, Except.bind, assertTruthAs, truth_scalar]
  split <;> rfl

theorem run_scalarResultAssign {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name : Source.Name) (reference : ModuleEntry.GlobalReference scope name) (value : Core.Module.Value)
    (rest : List (Instruction scope)) (lists : ListHeap := .empty) :
    runInstructionsIn space context (.scalar (.assign name reference (.scalarResult value)) :: rest) lists =
      runInstructionsIn (space.bindGlobal name (seededValue (Run.embed value))) context rest lists := by
  simp [runInstructionsIn, effectWithLists, effect, scalarBinding, evaluateScalar_scalarResult]
  rfl

theorem run_scalarResultAssert {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (value : Core.Module.Value) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.scalar (.assertion (.scalarResult value)) :: rest) =
      if value.truth then runInstructionsIn space context rest
      else ⟨space, .error (.raised (.assertionError .empty)), [], context.heap, Core.Module.ListHeap.empty⟩ := by
  by_cases h : value.truth <;> simp [runInstructionsIn, effectWithLists, effect, scalarBinding, assertOperand_scalarResult, h]

theorem effect_conditionalAssign {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name : Source.Name) (reference : ModuleEntry.GlobalReference scope name) (selected : ModuleEntry.Operand scope) :
    effect space context (.scalar (.assign name reference selected.conditionalResult)) =
      let result : Core.Module.SeededCall.Result := match selected with
        | .boolean value => .ok (.bool value)
        | other => evaluateScalar space false other
      (⟨(result.map fun value => some (name, value)).mapError ModuleFailure.ofCall, [], none⟩, context.heap) := by
  simp only [effect, scalarBinding, evaluateScalar_conditionalResult]

theorem effect_conditionalAssert {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (selected : ModuleEntry.Operand scope) :
    effect space context (.scalar (.assertion selected.conditionalResult)) =
      let result : Core.Module.SeededCall.Result := match selected with
        | .boolean value => .ok (.bool value)
        | other => evaluateScalar space false other
      let checked := result.bind fun value => assertTruthAs true value context.heap
      (⟨(checked.map fun _ => none).mapError ModuleFailure.ofCall, [], none⟩, context.heap) := by
  simp only [effect, scalarBinding, assertOperand, evaluateScalar_conditionalResult]

theorem nullaryInvocation_uncaptured (space : Namespace) (context : CallContext) (closure : Function)
    (unowned : context.frameBuiltins = none) :
    nullaryInvocation space context closure = callbackInvocation space context.heap closure := by
  simp [nullaryInvocation, unowned]

/-- A module binding wins; on its absence the raw function lookup cannot
consult the ambient Seeded builtin table. -/
theorem nullaryInvocation_capturedGlobals (space : Namespace) (context : CallContext) (closure : Function)
    (owner : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some owner) (name : String) :
    (nullaryInvocation space context closure).globals name =
      (capturedNativeRead space context.heap owner name).toOption.bind ordinaryValue? := by
  simp [nullaryInvocation, captured, Core.Module.Functions.Session.prepareCall]

theorem callback_path (space : Namespace) (context : CallContext) (closure : Function) :
    let invocation := callbackInvocation space context.heap closure
    let (events, residual) := invocation.runPrefix context.table context.fuel
    (Core.Closure.Executor.labelledWith context.table invocation.globals invocation.classBuilder).Path
      invocation.state events residual.state :=
  (callbackInvocation space context.heap closure).run_path context.table context.fuel

theorem callback_delivers {space : Namespace} {expectation : Expectation}
    {heap residual : Heap} {result : Core.Closure.Result} {observation : CallObservation} :
    observeCallback space expectation (.finished heap result) = (.ok observation, residual) ↔
      let inner := (result.map seededValue).mapError (callbackError (applyGlobalWrites space heap))
      Delivers expectation inner observation.result ∧
        observation.caught = expectation.caught? inner ∧ residual = heap := by
  cases observation
  simp [observeCallback, observeCallbackWith, Expectation.delivers_iff.symm, eq_comm, and_assoc]

theorem invokeCall_published {space : Namespace} {context : CallContext} {closure : Function}
    (expectation : Expectation)
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (published : closure ∈ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (noParameters : definition.parameters.slots = []) :
    invokeCall space context (.helper (.assertRaises expectation.onReturn))
        [.exceptionClass expectation.expected, .function closure] =
      invokeCallback space context expectation closure := by
  cases expectation
  simp [invokeCall, CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, Core.Module.SeededCall.Request.decode, published, resolved,
    noParameters]

theorem callback_fault (space : Namespace) (expectation : Expectation) (heap : Heap)
    (stack : Core.Closure.Executor.Stack) (fault : Fault) :
    observeCallback space expectation (.faulted heap stack fault) = (.error (.callbackFault fault), heap) := rfl

theorem callback_seedOnlyGlobal {space : Namespace} {heap : Heap} {name : String} {value : Value}
    (found : space.lookupGlobal name = some value) (unsupported : ordinaryValue? value = none) :
    (callbackSession space heap).globals name = none ∧
      callbackError space (.nameError name) = .unsupported := by
  simp [callbackSession, callbackError, found, unsupported]

theorem failing_instruction {scope : Source.Scope} {space : Namespace} {instruction : Instruction scope}
    {rest : List (Instruction scope)} {error : ModuleFailure}
    {context : CallContext} {lists : Core.Module.ListHeap}
    (failed : (effectWithLists space context instruction lists).1.1.binding = .error error) :
    runInstructionsIn space context (instruction :: rest) lists =
      let ((item, heap), reachedLists) := effectWithLists space context instruction lists
      ⟨item.reachedNamespace space, .error error, item.calls, heap, reachedLists⟩ := by
  cases instruction <;> simp only [runInstructionsIn, failed]
  case tryCalls plan =>
    simp only [runTryCallsAdjacent]
    cases completion : (runTryCalls space context plan).completion with
    | ok _ => simp [effectWithLists, effect, completion, Except.map] at failed
    | error actual =>
      have same : actual = error := by simpa [effectWithLists, effect, completion, Except.map] using failed
      subst error
      simp [effectWithLists, effect, completion, TryReached.namespaceIn,
        Effect.reachedNamespace, Except.map]

/-- A failed producer read has no receipt or allocation, even when its
name is present in the unrelated ambient stock table. -/
theorem observeIdentityListAssertion_lookupError (space : Namespace) (context : CallContext)
    (plan : Core.Closure.Executor.IdentityList.Assertion) (error : ModuleFailure)
    (lookup : readIndexedReceiver (applyGlobalWrites space context.heap) context plan.source.name = .error error) :
    observeIdentityListAssertion space context plan = (⟨.error error, [], none⟩, context.heap) := by
  simp [observeIdentityListAssertion, lookup, Except.map]

theorem readTupleCallName_captured (space : Namespace) (context : CallContext)
    (name : String) (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object) :
    readTupleCallName space context name =
      capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name := by
  simp [readTupleCallName, captured]

theorem observeCapturedTupleNested_outer_error (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String)
    (inputs : List Core.Module.Functions.Operand) (remaining : List Argument) (error : ModuleFailure)
    (lookup : readTupleCallName space context name = .error error) :
    observeCapturedTupleNested space context destination name inputs remaining =
      (⟨.error error, [], none⟩, context.heap) := by
  simp [observeCapturedTupleNested, lookup]

theorem observeTupleIdentityCall_missing (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) {name : String} (test : TupleIdentity.Test)
    (missing : readTupleCallName space context name = .error (.raised (.runtime (.nameError name))))
    (allowIterator : Bool := true) :
    observeTupleIdentityCall space context destination name test allowIterator =
      (⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap) := by
  simp only [observeTupleIdentityCall, missing]
  rfl

theorem observeTupleIdentityCall_argument_failure (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) {name : String} (test : TupleIdentity.Test)
    {callee : Value} {error : ModuleFailure} (saved : readTupleCallName space context name = .ok callee)
    (failed : test.evaluate context.heap
      (fun name => (readTupleCallName space context name).map ordinaryValue?) .unsupported = .error error) :
    observeTupleIdentityCall space context destination name test =
      (⟨.error error, [], none⟩, context.heap) := by
  simp only [observeTupleIdentityCall, saved, failed]
  rfl

theorem observeTupleIdentityCall_helper (space : Namespace) (context : CallContext)
    {name : String} (test : TupleIdentity.Test) {answer : Bool}
    (saved : readTupleCallName space context name = .ok (.helper .assertTrue))
    (evaluated : test.evaluate context.heap
      (fun name => (readTupleCallName space context name).map ordinaryValue?) .unsupported = .ok answer) :
    observeTupleIdentityCall space context .discard name test =
      (acceptObservation .discard name
        (Core.Module.SeededCall.invokeObserved (.helper .assertTrue) [.bool answer]), context.heap) := by
  simp only [observeTupleIdentityCall, saved, evaluated]
  rfl

theorem invokeDescriptor_tuple_text_empty (heap : Heap) {text : Core.Text} (empty : text.points = []) :
    invokeDescriptor heap (.builtin .tuple) [.text text] = (⟨.ok (.returnedTuple []), none⟩, heap) := by
  simp [invokeDescriptor, Core.Text.singletons_empty empty, Heap.materializeFreshTuple, seededValue]

theorem invokeDescriptor_tuple_text_fresh (heap : Heap) {text first : Core.Text} {tail : List Core.Text}
    (split : text.singletons = first :: tail) :
    let items : List Core.Module.TupleDispatch.Element := .text first :: tail.map .text
    invokeDescriptor heap (.builtin .tuple) [.text text] =
      (⟨.ok (.tupleObject ⟨some heap.next, items⟩), none⟩, (heap.allocate (.tuple items)).2) := by
  simp [invokeDescriptor, split, Heap.materializeFreshTuple, Heap.allocate, seededValue]

theorem observeTupleFromListDisplay_stock (space : Namespace) (heap : Heap) (lists : ListHeap)
    (contents : List Core.Module.Value) (stock : space.lookupGlobal "tuple" = some (.builtin .tuple)) :
    let (value, reached) := heap.materializeFreshTuple (contents.map .scalar)
    observeTupleFromListDisplay space heap lists contents =
      ((⟨.ok (seededValue value), none⟩, reached), (lists.allocate contents).2) := by
  simp [observeTupleFromListDisplay, observeTupleFromListDisplayBound, tupleBinding, tupleBindingOf, stock, Core.Module.TupleDispatch.constructFromListDisplay_stock]

theorem observeTupleFromListDisplay_stock_notList (space : Namespace) (heap : Heap) (lists : ListHeap)
    (contents : List Core.Module.Value) (object : ListObject)
    (stock : space.lookupGlobal "tuple" = some (.builtin .tuple)) :
    (observeTupleFromListDisplay space heap lists contents).1.1.result ≠ .ok (.listObject object) := by
  rw [observeTupleFromListDisplay_stock space heap lists contents stock]
  cases contents <;> simp [seededValue, Heap.allocate]

theorem observeTupleFromListDisplay_mask (space : Namespace) (heap : Heap) (lists : ListHeap)
    (contents : List Core.Module.Value) (masked : space.lookupGlobal "tuple" = some .none) :
    observeTupleFromListDisplay space heap lists contents =
      ((⟨.error (.raised (.runtime .notCallable)), none⟩, heap), (lists.allocate contents).2) := by
  simp [observeTupleFromListDisplay, observeTupleFromListDisplayBound, tupleBinding, tupleBindingOf, masked,
    (Core.Module.TupleDispatch.constructFromListDisplay_mask lists contents).1, TupleChain.runtimeError?]

theorem observeListDisplayCall_missing (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (display : ListDisplay.Display) (lists : ListHeap)
    {name : String} (missing : space.lookupGlobal name = none) :
    observeListDisplayCall space context destination name display lists =
      ((acceptObservation destination name ⟨.error (.raised (.runtime (.nameError name))), none⟩,
        context.heap), lists) := by
  simp [observeListDisplayCall, missing]

theorem observeListDisplayCall_prepared (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (display : ListDisplay.Display) (lists : ListHeap)
    {name : String} {callee : Value} {contents : List Core.Module.Value}
    (resolved : space.lookupGlobal name = some callee)
    (legacy : (ordinaryValue? callee).any (usesLiveList display) = false)
    (evaluated : display.items.mapM (ListDisplay.Item.eval (readListItem space)) = .ok contents) :
    observeListDisplayCall space context destination name display lists =
      (observeRemainingCallIn space context destination name callee
        [listDisplayArgument display (lists.allocate contents).1] [], (lists.allocate contents).2) := by
  simp [observeListDisplayCall, resolved, legacy, display.prepare_allocated _ _ _ evaluated]

theorem observeListDisplayCall_assertTrue (space : Namespace) (context : CallContext)
    (name : String) (items : List ListDisplay.Item) (lists : ListHeap) (contents : List Core.Module.Value)
    (resolved : space.lookupGlobal name = some (.helper .assertTrue))
    (evaluated : items.mapM (ListDisplay.Item.eval (readListItem space)) = .ok contents) :
    let object := (lists.allocate contents).1
    let result := if contents.isEmpty then .error (.raised (.assertionError (.listObject object))) else .ok .none
    observeListDisplayCall space context .discard name ⟨items, false⟩ lists =
      ((acceptObservation .discard name ⟨result, none⟩ context.heap, context.heap), (lists.allocate contents).2) := by
  rw [observeListDisplayCall_prepared space context .discard ⟨items, false⟩ lists resolved (by rfl) evaluated]
  simp [observeRemainingCallIn, observeArgumentsIn, listDisplayArgument, invokeNestedTarget, invokeDescriptor,
    Core.Module.SeededCall.invokeObserved, Core.Module.SeededCall.Request.decode,
    Core.Module.SeededCall.invoke_assertTrue_listObject, Core.Module.ListHeap.allocate]

theorem observeCapturedTupleFromListDisplay_outer_error (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (remaining : List Argument)
    (contents : List Core.Module.Value) (lists : ListHeap) (error : ModuleFailure)
    (lookup : readTupleCallName space context name = .error error) :
    observeCapturedTupleFromListDisplay space context destination contents (some (name, remaining)) lists =
      ((⟨.error error, [], none⟩, context.heap), lists) := by
  simp [observeCapturedTupleFromListDisplay, Option.mapM, lookup, Except.map]

theorem observeTupleFromListDisplayCall_outer_missing (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (lists : ListHeap) {name : String}
    (contents : List Core.Module.Value) (remaining : List Argument) (missing : space.lookupGlobal name = none) (ambient : context.frameBuiltins = none) :
    observeTupleFromListDisplayCall space context destination contents (some (name, remaining)) lists =
      ((⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap), lists) := by
  simp [observeTupleFromListDisplayCall, ambient, missing]

theorem run_literalArmBoolean {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (value : Bool) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.scalar (ModuleEntry.Action.assertion (.boolean value)).inLiteralArm :: rest) =
      if value then runInstructionsIn space context rest
      else ⟨space, .error (.raised (.assertionError .empty)), [], context.heap, Core.Module.ListHeap.empty⟩ := by
  cases value <;> simp [Action.inLiteralArm, runInstructionsIn, effectWithLists, effect, scalarBinding, assertOperand,
    evaluateScalar, lowerScalarOperand, Core.Module.SeededCall.Operand.eval] <;> rfl

theorem readSequenceLength_ok_iff (space : Namespace) (length : Nat) (value : Int) :
    readSequenceLength space length = .ok value ↔
      space.lookupGlobal "len" = some (.builtin .len) ∧ value = Int.ofNat length :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.IntegerBuiltin.readSequenceLength_ok_iff space length value

theorem readSequenceLength_shadow (space : Namespace) (length : Nat) (value : Value)
    (found : Core.Module.SeededCall.lookupBinding space.moduleGlobals "len" = some value) :
    readSequenceLength space length = readSequenceLength { space with builtins := [] } length := by
  simp [readSequenceLength, Core.Module.SeededCall.Namespace.lookupGlobal, found]

theorem readOrdinal_ok_iff (space : Namespace) (point : UInt32) (valid : point.toNat < 0x110000) (value : Int) :
    readIntegerBuiltin space (.ordinal point valid) = .ok value ↔
      space.lookupGlobal "ord" = some (.builtin .ord) ∧ value = Int.ofNat point.toNat :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.IntegerBuiltin.readOrdinal_ok_iff space point valid value

theorem run_assertIntegerBuiltin {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (lists : ListHeap) (test : IntegerBuiltinTest scope) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.assertIntegerBuiltin test :: rest) lists =
      let result := readIntegerBuiltin space test.argument
      let receipt : CallEvent := ⟨test.argument.name, ⟨result.map .int, none⟩⟩
      match result.bind (checkIntegerBuiltinResult space test) with
      | .error error => ⟨space, .error (.ofCall error), [receipt], context.heap, lists⟩
      | .ok () =>
        let tail := runInstructionsIn space context rest lists
        { tail with calls := receipt :: tail.calls } :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.IntegerBuiltin.run_assertIntegerBuiltin
    space context lists test rest

theorem run_assertSequenceLength {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (test : SequenceLengthTest scope) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.assertSequenceLength test :: rest) =
      let result := readSequenceLength space test.length
      let receipt : CallEvent := ⟨"len", ⟨result.map .int, none⟩⟩
      match result.bind (checkSequenceLengthResult space test) with
      | .error error => ⟨space, .error (.ofCall error), [receipt], context.heap, Core.Module.ListHeap.empty⟩
      | .ok () =>
        let tail := runInstructionsIn space context rest
        { tail with calls := receipt :: tail.calls } :=
  run_assertIntegerBuiltin space context .empty test.toIntegerBuiltin rest

theorem constructList_ok_iff (space : Namespace) (heap : ListHeap) (argument : ListConstructorArgument)
    (object : ListObject) (updated : ListHeap) :
    constructList space heap argument = (.ok object, updated) ↔
      space.lookupGlobal "list" = some (.builtin .list) ∧
        let (contents, reached) := prepareListArgument heap argument
        reached.allocate contents = (object, updated) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.ListConstruction.constructList_ok_iff
    space heap argument object updated

theorem readBoolCall_missing {scope : Source.Scope} (space : Namespace)
    (argument : Option (Operand scope)) (missing : space.lookupGlobal "bool" = none) :
    readBoolCall space argument = .error (.raised (.runtime (.nameError "bool"))) := by
  simp [readBoolCall, missing]

theorem readBoolCall_argument_error {scope : Source.Scope} (space : Namespace)
    (argument : Option (Operand scope)) (callee : Value) (error : Failure)
    (found : space.lookupGlobal "bool" = some callee)
    (failed : argument.mapM (evaluateScalar space true) = .error error) :
    readBoolCall space argument = .error error := by
  simp [readBoolCall, found, failed, Except.bind]

theorem readBoolCall_stock {scope : Source.Scope} (space : Namespace)
    (argument : Option (Operand scope)) (value : Option Value)
    (found : space.lookupGlobal "bool" = some (.builtin .bool))
    (prepared : argument.mapM (evaluateScalar space true) = .ok value) :
    readBoolCall space argument = (match scalar? (value.getD .none) with
      | some scalar => .ok scalar.truth
      | none => .error .unsupported) := by
  simp [readBoolCall, found, prepared, Except.bind]
  cases scalar? (value.getD .none) <;> rfl

theorem run_assertBoolIdentity {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (lists : ListHeap) (test : BoolIdentityTest scope) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.assertBoolIdentity test :: rest) lists =
      let result := readBoolCall space test.argument
      let receipt : CallEvent := ⟨"bool", ⟨result.map .bool, none⟩⟩
      match result.bind (checkBoolIdentityResult space test) with
      | .error error => ⟨space, .error (.ofCall error), [receipt], context.heap, lists⟩
      | .ok () =>
        let tail := runInstructionsIn space context rest lists
        { tail with calls := receipt :: tail.calls } :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.BoolIdentity.run_assertBoolIdentity
    space context lists test rest

theorem constructList_shadow (space : Namespace) (heap : ListHeap) (argument : ListConstructorArgument)
    (value : Value) (found : Core.Module.SeededCall.lookupBinding space.moduleGlobals "list" = some value) :
    constructList space heap argument = constructList { space with builtins := [] } heap argument := by
  simp [constructList, Core.Module.SeededCall.Namespace.lookupGlobal, found]

theorem constructList_missing (space : Namespace) (heap : ListHeap) (argument : ListConstructorArgument)
    (missing : space.lookupGlobal "list" = none) :
    constructList space heap argument = (.error (.raised (.runtime (.nameError "list"))), heap) := by
  simp [constructList, missing]

theorem run_assertListConstruction {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (lists : ListHeap) (test : ListConstructionTest scope) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.assertListConstruction test :: rest) lists =
      let outcome := evaluateListConstruction space lists test
      match outcome.checked with
      | .error error => ⟨space, .error (.ofCall error), [outcome.receipt], context.heap, outcome.lists⟩
      | .ok () =>
        let tail := runInstructionsIn space context rest outcome.lists
        { tail with calls := outcome.receipt :: tail.calls } :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.ListConstruction.run_assertListConstruction
    space context lists test rest

theorem tupleBinding_shadow (space : Namespace) (value : Value)
    (found : Core.Module.SeededCall.lookupBinding space.moduleGlobals "tuple" = some value) :
    tupleBinding space = tupleBinding { space with builtins := [] } := by
  simp [tupleBinding, Core.Module.SeededCall.Namespace.lookupGlobal, found]

theorem checkTupleChain_corresponds {scope : Source.Scope} (space : Namespace)
    (session : Core.Module.Functions.Session) (test : TupleChainTest scope)
    (lookup : tupleLookup space = Run.tupleLookup session) :
    checkTupleChain space test = (Run.checkTupleChain session test).mapError (fun
      | .assertionError => .raised (.assertionError .empty)
      | .raised error => .raised (.runtime error)
      | _ => .unsupported) := by
  simp only [checkTupleChain, lookup, Run.checkTupleChain]
  cases (TupleChain.evaluate (Run.tupleLookup session) test).result with
  | ok value => cases value <;> rfl
  | error failure => cases failure <;> rfl

theorem run_assertTupleChain {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (lists : ListHeap) (test : TupleChainTest scope) (rest : List (Instruction scope)) :
    runInstructionsIn space context (.assertTupleChain test :: rest) lists =
      match checkTupleChain space test with
      | .error error => ⟨space, .error (.ofCall error), [], context.heap, lists⟩
      | .ok () => runInstructionsIn space context rest lists := by
  simp only [runInstructionsIn, effectWithLists, effect]
  cases checkTupleChain space test with | error _ => rfl | ok value => cases value; rfl

/-- Settle one direct discard call from the actual executor state. A
finished call emits one receipt before its tail, and a failed call skips the tail. -/
theorem run_directDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsPublishedCall closure = true)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call .discard name [] :: rest) =
      let invocation := nullaryInvocation space context closure
      match (invocation.runPrefix context.table context.fuel).2.state with
      | .finished heap (.ok value) =>
        let tail := runInstructionsIn (applyGlobalWrites space heap) { context with heap := heap.clearGlobalWrites } rest
        { tail with calls := ⟨name, ⟨.ok (seededValue value), none⟩⟩ :: tail.calls }
      | .finished heap (.error error) =>
        let failure := nullaryError space context heap error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_directDiscard found admitted nonTuple

theorem run_directDiscard_unsupported {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (rejected : context.acceptsPublishedCall closure = false)
    (notSaved : closure ∉ context.savedPublished) (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call .discard name [] :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_directDiscard_unsupported found rejected notSaved nonTuple

/-- For the sole saved formal, the binder supplies the literal only in the
absence of an actual; an override occupies the original slot. -/
theorem savedHelperSingleDefault {layout : Core.Closure.Layout} {parameters : Core.Closure.Parameters layout}
    (defaults : Core.Closure.Call.PositionalDefaults parameters) (arity : parameters.slots.length = 1)
    (saved : Int) (values : defaults.values = [.int saved]) (override : Option Int) :
    defaults.complete (override.toList.map Core.Closure.Value.int) = .ok [.int (override.getD saved)] :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.savedHelperSingleDefault
    defaults arity saved values override

/-- Neither discard nor the helper bridge inserts omitted arguments. -/
theorem prepareSavedPositionals_ints {context : CallContext} {closure : Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (integers : List Int) (bounded : integers.length ≤ 9)
    (recorded : closure ∈ context.savedPublished) (notFixed : closure ∉ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (checked : savedDiscardProfile definition = true) :
    prepareSavedPositionals? context closure (integers.map .int) = some (positionalIntOperands integers) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.prepareSavedPositionals_ints
    integers bounded recorded notFixed resolved checked

theorem observeSavedHelperArgument_project {space : Namespace} {context : CallContext} {name : String}
    {arguments actuals : List Core.Module.Functions.Operand} {closure : Function} {values : List Value}
    (selected : Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) =
      .ok (.function closure, values)) (prepared : prepareSavedPositionals? context closure values = some actuals) :
    observeSavedHelperArgument space context name arguments =
      argumentObservation name (observeDirectCall space (ordinaryCall space context closure actuals)) := by
  simp [observeSavedHelperArgument, selected, prepared]

/-- For the checked call-free body there is one inner entry and no second
entry in its continuation. Default completion is the original binder. -/
theorem observeSavedHelperArgument_once {space : Namespace} {context : CallContext} {name : String}
    {arguments : List Core.Module.Functions.Operand} (closure : Function) (integers : List Int) (fuel : Nat)
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout)
    (selected : Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) =
      .ok (.function closure, integers.map .int))
    (prepared : prepareSavedPositionals? context closure (integers.map .int) = some (positionalIntOperands integers))
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition closure definition (integers.map Core.Closure.Value.int)
      context.heap = .ok environment) (allowed : collectorBody definition.body = true) :
    (observeSavedHelperArgument space context name arguments = argumentObservation name
      (observeDirectCall space (ordinaryCall space context closure (positionalIntOperands integers)))) ∧
    let invocation := (callbackSession space context.heap).prepareCall .discard (.literal (.function closure))
      (positionalIntOperands integers)
    ∃ tail, (invocation.runPrefix context.table (fuel + 1)).1 = .enter (.function closure) :: tail ∧
      tail.all (fun | .enter _ => false | _ => true) = true :=
  ⟨observeSavedHelperArgument_project selected prepared,
    directCollectorTrace_once space context closure integers definition environment fuel resolved bound allowed⟩

theorem observeSavedHelperArgument_unresolved {space : Namespace} {context : CallContext} {name : String}
    {arguments : List Core.Module.Functions.Operand} {failure : Failure}
    (failed : Core.Module.SeededCall.resolveCall space #v[] (.global name) (arguments.map lowerCallOperand) =
      .error failure) :
    observeSavedHelperArgument space context name arguments =
      argumentObservation name (.ok ⟨.error failure, none⟩, context.heap) := by
  simp [observeSavedHelperArgument, failed]

/-- An unsettled inner call cannot dispatch the saved helper or give it a receipt. -/
theorem settleSavedHelperArgument_fault (space : Namespace) (context : CallContext) (outer inner : String)
    (callee : Value) (expected : Core.Module.Functions.Operand) (heap : Heap) (stack : Core.Closure.Executor.Stack)
    (fault : Core.Closure.Executor.Fault) :
    settleSavedHelperArgument space context outer callee expected
      (argumentObservation inner (observeDirectCall space (.faulted heap stack fault))) =
        (⟨.error (.directCallFault fault), [], none⟩, heap) := rfl

/-- A Python failure keeps the inner observation but has no outer observation. -/
theorem settleSavedHelperArgument_failure (space : Namespace) (context : CallContext) (outer : String)
    (callee : Value) (expected : Core.Module.Functions.Operand) (heap : Heap)
    (failure : ModuleFailure) (calls : List CallEvent) :
    settleSavedHelperArgument space context outer callee expected (.error failure, calls, heap) =
      (⟨.error failure, calls, none⟩, heap) := rfl

/-- The actual returned integer replaces no source actual and is used on the
same descriptor even if the inner call changed its global binding. -/
theorem settleSavedHelperArgument_int (space : Namespace) (context : CallContext) (outer : String)
    (actual expected : Int) (heap : Heap) (calls : List CallEvent) :
    settleSavedHelperArgument space context outer (.helper .assertEqual) (.literal (.int expected))
      (.ok (.int actual), calls, heap) =
    let (result, reached) := invokeDescriptor heap (.helper .assertEqual) [.int actual, .int expected] context.frameBuiltins
    let effect := acceptObservation .discard outer result reached
    ({ effect with calls := calls ++ effect.calls }, reached) := by
  simp [settleSavedHelperArgument, observeRemainingCallIn, observeArgumentsIn, observeArgumentIn,
    lowerCallOperand, Core.Module.SeededCall.Operand.eval, invokeNestedTarget, invokeDescriptor, Except.mapError, Except.map]

/-- A failed captured filter lookup retains the state reached by the protected
operation; neither the arm nor a later filter runs. The separate cleanup
rule still applies if cleanup was present. -/
theorem finishTryPlan_capturedFilter_lookupError {scope : Source.Scope} (space : Namespace)
    (step : Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (before : TryReached) (object : Core.Module.Dictionary.Object) (pending : Raised)
    (name : String) (error : ModuleFailure) (plan : ExceptionalTry.Plan (TryStep scope))
    (first : ∃ arm rest target, plan.handlers = .named name arm target :: rest)
    (noCleanup : plan.cleanup = [])
    (lookup : capturedNativeRead (applyGlobalWrites (before.namespaceIn space) before.heap)
      before.heap object name = .error error) :
    finishTryPlan space step none ⟨before, .error (.raised pending)⟩ plan (some object) =
      ⟨before, .error error⟩ := by
  obtain ⟨arm, rest, target, first⟩ := first
  simp [finishTryPlan, ExceptionalTry.afterBodyWith, ExceptionalTry.selectHandler, first, matchCapturedHandler, lookup,
    ModuleFailure.isPythonError, ExceptionalTry.runCleanup, ExceptionalTry.Outcome.canEnterCleanup,
    ExceptionalTry.runReachedSuite, noCleanup, ExceptionalTry.Outcome.afterCleanup, bind, Except.bind]

/-- A successful first operation does not authorize captured matching for a
later fault, even if the first operation admits this filter profile. -/
theorem runTryPlan_checkedFirst_success {scope : Source.Scope} (space : Namespace)
    (step : Bool → Option ModuleFailure → TryReached → TryStep scope → ExceptionalTry.Outcome TryReached ModuleFailure)
    (inherited : Option ModuleFailure) (before ready : TryReached) (object : Core.Module.Dictionary.Object)
    (plan : ExceptionalTry.Plan (TryStep scope)) (head : TryStep scope) (tail : List (TryStep scope))
    (body : plan.body = head :: tail) (cls : Core.Closure.ExceptionClass)
    (origin : firstHandlerOrigin? (before.namespaceIn space) before.heap head = some cls)
    (success : step true inherited before head = ⟨ready, .ok ()⟩) :
    runTryPlan space step inherited before plan (some object) =
      finishTryPlan space step inherited (ExceptionalTry.runReachedSuite (step true inherited) ready tail) plan := by
  simp [runTryPlan, body, origin, success]

theorem observeCapturedNestedEquality_lookupError {space : Namespace} {context : CallContext}
    {object : Core.Module.Dictionary.Object} {name : String} {arguments : List Argument} {error : ModuleFailure}
    (lookup : capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name = .error error) :
    observeCapturedNestedEquality space context object name arguments =
      (⟨.error error, [], none⟩, context.heap) := by
  simp [observeCapturedNestedEquality, lookup]

theorem settleNullaryInteger_error (plan : NullaryIntegerActual.Plan) (error : ModuleFailure)
    (calls : List CallEvent) (heap : Core.Closure.Heap) :
    settleNullaryInteger plan (.error error, calls, heap) = (.error error, calls, heap) := rfl

theorem observeNullaryInteger_lookupFailure (space : Namespace) (context : CallContext)
    (plan : NullaryIntegerActual.Plan) (error : ModuleFailure)
    (missing : readIndexedReceiver (applyGlobalWrites space context.heap) context plan.callee = .error error) :
    observeNullaryInteger space context plan = (.error error, [], context.heap) := by
  simp [observeNullaryInteger, missing]

theorem observeModuleNestedCallIn_nullaryIntegerLookupFailure (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument)
    (error : ModuleFailure) (checked : arguments.any Argument.isNullaryInteger = true)
    (notCollector : observeIntegerCollectorEquality? space context destination name arguments = none)
    (missing : readIndexedReceiver (applyGlobalWrites space context.heap) context name = .error error) :
    observeModuleNestedCallIn space context destination name arguments =
      (⟨.error error, [], none⟩, context.heap) := by
  simp [observeModuleNestedCallIn, notCollector, checked, missing]

theorem observeModuleNestedCallIn_integerCollector (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument)
    (observed : Effect × Heap)
    (selected : observeIntegerCollectorEquality? space context destination name arguments = some observed) :
    observeModuleNestedCallIn space context destination name arguments = observed := by
  simp [observeModuleNestedCallIn, selected]

theorem observeModuleNestedCallIn_capturedLookupError {space : Namespace} {context : CallContext}
    {object : Core.Module.Dictionary.Object} {name : String} {arguments : List Argument} {error : ModuleFailure}
    (captured : context.frameBuiltins = some object) (numeric : arguments.any Argument.isReciprocal = false)
    (stock : arguments.any Argument.isRangeArgument = false)
    (checked : capturedNestedEquality? .discard name arguments = true)
    (notArithmetic : arguments.any Argument.isNullaryInteger = false)
    (notCollector : observeIntegerCollectorEquality? space context .discard name arguments = none)
    (lookup : capturedNativeRead (applyGlobalWrites space context.heap) context.heap object name = .error error) :
    observeModuleNestedCallIn space context .discard name arguments =
      (⟨.error error, [], none⟩, context.heap) := by
  cases constructor : capturedTupleInputs? arguments <;>
    by_cases generator : arguments.any (generatorArgument space context) = true <;>
    simp [observeModuleNestedCallIn, notCollector, notArithmetic, captured, constructor, Option.filter, stock, numeric, capturedNestedRoute?,
      checked, observeCapturedNestedEquality, observeCapturedTupleNested, readTupleCallName, lookup, generator]

theorem observeModuleNestedCallIn_missing {space : Namespace} {context : CallContext}
    {destination : Core.Module.Functions.Destination} {name : String} {arguments : List Argument}
    (nonTuple : context.frameBuiltins.bind (fun _ => capturedTupleInputs? arguments) = none)
    (generator : context.frameBuiltins.filter (fun _ => arguments.any (generatorArgument space context)) = none)
    (stock : context.frameBuiltins.filter (fun _ => arguments.any Argument.isRangeArgument) = none)
    (ambient : context.frameBuiltins.filter (fun _ => arguments.any Argument.isReciprocal) = none)
    (outside : context.frameBuiltins.filter (fun _ => capturedNestedRoute? space context destination name arguments) = none)
    (notCollector : observeIntegerCollectorEquality? space context destination name arguments = none)
    (notArithmetic : arguments.any Argument.isNullaryInteger = false)
    (notField : observeCapturedFieldEquality? space context destination name arguments = none)
    (missing : space.lookupGlobal name = none) : observeModuleNestedCallIn space context destination name arguments =
      (⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap) := by
  simp [observeModuleNestedCallIn, notCollector, notArithmetic, nonTuple, generator, stock, ambient, outside,
    notField, missing]

theorem observeModuleNestedCallIn_other {space : Namespace} {context : CallContext}
    {outer inner : String} {callee : Value} {arguments : List Core.Module.Functions.Operand} {expected : Int}
    (found : space.lookupGlobal outer = some callee)
    (nonTuple : inner ≠ "tuple")
    (notGenerator : context.frameBuiltins.filter (fun _ =>
      ([.call inner arguments, .scalar (.literal (.int expected))] : List Argument).any
        (generatorArgument space context)) = none)
    (notCaptured : context.frameBuiltins.filter (fun _ => capturedNestedRoute? space context .discard outer
      [.call inner arguments, .scalar (.literal (.int expected))]) = none)
    (notLinked : boundedLinkedTextActuals? arguments = false)
    (notCollector : observeIntegerCollectorEquality? space context .discard outer
      [.call inner arguments, .scalar (.literal (.int expected))] = none)
    (outside : ¬ (callee = .helper .assertEqual ∧ context.frameBuiltins = none ∧ savedHelperInputs arguments = true)) :
    observeModuleNestedCallIn space context .discard outer [.call inner arguments, .scalar (.literal (.int expected))] =
      observeNestedCallIn space context .discard outer [.call inner arguments, .scalar (.literal (.int expected))] := by
  have noReciprocal : context.frameBuiltins.filter (fun _ =>
      ([.call inner arguments, .scalar (.literal (.int expected))] : List Argument).any Argument.isReciprocal) = none := by
    cases context.frameBuiltins <;> rfl
  unfold observeModuleNestedCallIn
  have noStock : context.frameBuiltins.filter (fun _ =>
      ([.call inner arguments, .scalar (.literal (.int expected))] : List Argument).any Argument.isRangeArgument) = none := by
    cases context.frameBuiltins <;> rfl
  have notArithmetic : ([.call inner arguments, .scalar (.literal (.int expected))] : List Argument).any
      Argument.isNullaryInteger = false := rfl
  simp only [notCollector, notArithmetic, Bool.false_eq_true, ↓reduceIte]
  rw [notGenerator, noStock, noReciprocal, notCaptured]
  have noTuple : context.frameBuiltins.bind (fun _ => capturedTupleInputs?
      [.call inner arguments, .scalar (.literal (.int expected))]) = none := by
    cases context.frameBuiltins <;> simp [capturedTupleInputs?, nonTuple]
  rw [noTuple]
  have notLinkedSite : linkedTextEquality? outer [.call inner arguments, .scalar (.literal (.int expected))] = false := by
    by_cases name : outer = "___assertEqual" <;> simp [name, linkedTextEquality?, notLinked]
  simp [observeCapturedFieldEquality?, observeNestedCallIn, found, outside, notLinkedSite]

theorem observeModuleNestedCallIn_savedHelper {space : Namespace} {context : CallContext}
    {outer inner : String} {arguments : List Core.Module.Functions.Operand} {expected : Int}
    (found : space.lookupGlobal outer = some (.helper .assertEqual)) (ambient : context.frameBuiltins = none)
    (within : savedHelperInputs arguments = true)
    (notCollector : observeIntegerCollectorEquality? space context .discard outer
      [.call inner arguments, .scalar (.literal (.int expected))] = none) :
    observeModuleNestedCallIn space context .discard outer [.call inner arguments, .scalar (.literal (.int expected))] =
      settleSavedHelperArgument space context outer (.helper .assertEqual) (.literal (.int expected))
        (observeSavedHelperArgument space context inner arguments) := by
  have notLinked : boundedLinkedTextActuals? arguments = false := by
    cases arguments with
    | nil => rfl
    | cons first rest =>
      cases rest with
      | nil => simp [boundedLinkedTextActuals?]
      | cons second tail => simp [savedHelperInputs] at within
  have notLinkedSite : linkedTextEquality? outer [.call inner arguments, .scalar (.literal (.int expected))] = false := by
    by_cases name : outer = "___assertEqual" <;> simp [name, linkedTextEquality?, notLinked]
  simp [observeModuleNestedCallIn, observeCapturedFieldEquality?, Argument.isNullaryInteger,
    notCollector, found, ambient, within, notLinkedSite]

/-- The module commits the writes from the actual settled or faulted inner
heap through its existing observation boundary. -/
theorem effect_savedHelperActual {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {outer inner : String} {arguments : List Core.Module.Functions.Operand} {expected : Int}
    (found : space.lookupGlobal outer = some (.helper .assertEqual)) (ambient : context.frameBuiltins = none)
    (within : savedHelperInputs arguments = true)
    (notCollector : observeIntegerCollectorEquality? space context .discard outer
      [.call inner arguments, .scalar (.literal (.int expected))] = none) :
    effect (scope := scope) space context
      (.nestedCall .discard outer [.call inner arguments, .scalar (.literal (.int expected))]) =
      finishGlobalWrites space (settleSavedHelperArgument space context outer (.helper .assertEqual)
        (.literal (.int expected)) (observeSavedHelperArgument space context inner arguments)) := by
  rw [effect, observeModuleNestedCallIn_savedHelper found ambient within notCollector]

/-- A checked saved discard observes the very same Ordinary invocation on
actuals, with the existing reached-write and terminal-receipt projection. -/
theorem effect_savedDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {arguments : List Core.Module.Functions.Operand}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (integers : List Int) (bounded : integers.length ≤ 9)
    (selected : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, integers.map .int))
    (recorded : closure ∈ context.savedPublished) (notFixed : closure ∉ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (checked : savedDiscardProfile definition = true)
    (ambient : capturedFlatOperands? context .discard name arguments = none)
    (nonTuple : capturedTupleFlat context name = false) :
    effect (scope := scope) space context (.call .discard name arguments) .empty =
      finishGlobalWrites space (
        let actuals := integers.map fun value => Core.Module.Functions.Operand.literal (.int value)
        match observeDirectCall space (ordinaryCall space context closure actuals) with
        | (.ok result, heap) => (acceptObservation .discard name result heap, heap)
        | (.error error, heap) => (⟨.error error, [], none⟩, heap)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.effect_savedDiscard
    integers bounded selected recorded notFixed resolved checked ambient nonTuple

/-- At a checked Seeded assertion, Ordinary uses the very same invocation,
including its lookup, actuals, heap and subsequent executor prefix. -/
theorem prepareSeededStarredList_project (space : Namespace) (context : CallContext)
    {callee spread : String} {closure : Function} {object : Core.Closure.FlatList}
    {contents : List Core.Module.TupleDispatch.Element}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (argument : context.heap.lookupGlobal (callbackSession space context.heap).globals spread = some (.flatList object))
    (live : expandStarredList context.heap object = some contents)
    (allowed : context.acceptsStarredList closure contents = true) :
    let session := callbackSession space context.heap
    let prepared := prepareExpandedStarredCall session (.function closure) contents
    prepareStarredListAssertion session callee spread = .ok prepared ∧
      prepareSeededStarredList space context callee spread = .ok prepared :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.prepareSeededStarredList_project
    space context target argument live allowed

theorem observeStarredListIn_returned (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Heap} {value : Core.Closure.Value}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (returned : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.ok value)) :
    observeStarredListIn space context callee spread =
      (⟨if isStarredListNone value then .ok none else .error (.raised (.assertionError .empty)),
        [⟨callee, ⟨.ok (seededValue value), none⟩⟩], none⟩, heap) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeStarredListIn_returned
    space context prepared returned

theorem observeStarredListIn_raised (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Heap} {error : Core.Closure.RuntimeError}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (raised : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.error error)) :
    let failure := callbackError (applyGlobalWrites space heap) error
    observeStarredListIn space context callee spread =
      (⟨.error (.ofCall failure), [⟨callee, ⟨.error failure, none⟩⟩], none⟩, heap) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.observeStarredListIn_raised
    space context prepared raised

/-- The checked scalar fails in preparation with the same actual
function and argument in both profiles. No invocation is constructed. -/
theorem protectedStarredFailure_scalar_project (space : Namespace) (context : CallContext)
    {callee : String} {closure : Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (recorded : closure ∈ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (eligible : protectedStarredSignature definition = true) (argument : Core.Module.Value) :
    let session := callbackSession space context.heap
    let error := Core.Closure.RuntimeError.starredArgumentNotIterable closure argument
    prepareProtectedStarredDiscard session context.table callee (.inr argument) = .error (.raised error) ∧
      protectedStarredFailure space context callee (.inr argument) = .raised (.runtime error) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.protectedStarredFailure_scalar_project
    space context target recorded resolved eligible argument

/-- On the reached projected namespace, absent and stock-class filters
get the same lookup and match result in both runners. -/
theorem matchHandler_starredStock_project (space : Namespace) (heap : Heap)
    (closure : Function) (argument : Core.Module.Value) (filter : String) (kind : Option Core.Closure.ExceptionClass)
    (visible : space.lookupGlobal filter = kind.map Value.exceptionClass) :
    let error := Core.Closure.RuntimeError.starredArgumentNotIterable closure argument
    ((Run.matchHandler (callbackSession space heap) (.raised error) filter).mapError
      (fun | .raised raised => ModuleFailure.raised (.runtime raised) | _ => .unsupported)) =
        matchHandler space (.raised (.runtime error)) filter :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.matchHandler_runtimeStock_project
    space heap (.starredArgumentNotIterable closure argument) filter kind visible

/-- On the prepared reached state, the same binder failure leaves Ordinary
with just its terminal event, not an entry, and no Seeded call is made. -/
theorem protectedArityFailure_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {actuals : List Core.Closure.Value} {heap : Heap}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (checked : protectedArityOperands arguments = true)
    (prepared : prepareProtectedArityInputs (callbackSession space context.heap) name arguments =
      .ok (.function closure, actuals) heap)
    (recorded : closure ∈ context.published) (integers : actuals.all exactArityActual = true)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (noMapping : definition.keywordCollector = none)
    (positive : 0 < definition.parameters.slots.length) (bounded : definition.parameters.slots.length ≤ 3)
    (mismatch : actuals.length ≠ definition.parameters.slots.length)
    (live : Core.Closure.Call.firstDangling closure heap = none) :
    let error := Core.Closure.RuntimeError.positionalArity definition.parameters.slots.length actuals.length
    let ordinary := ((callbackSession space context.heap).prepareCall .discard (.readGlobal name) arguments).runPrefix
      context.table 2
    prepareProtectedArityFailure? space context name arguments = some (.raised (.runtime error), heap) ∧
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.protectedArityFailure_withinProfile_project
    space context checked prepared recorded integers resolved fixed noDefaults noMapping (Or.inl positive) bounded mismatch live

/-- The checked nullary mismatch uses the same pre-entry binder failure on
both sides, and Ordinary's only event is terminal. -/
theorem protectedNullaryArityFailure_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {argument : Int} {heap : Heap}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (checked : protectedArityOperands arguments = true)
    (prepared : prepareProtectedArityInputs (callbackSession space context.heap) name arguments =
      .ok (.function closure, [.int argument]) heap)
    (recorded : closure ∈ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (noMapping : definition.keywordCollector = none) (nullary : definition.parameters.slots.length = 0)
    (live : Core.Closure.Call.firstDangling closure heap = none) :
    let error := Core.Closure.RuntimeError.positionalArity 0 1
    let ordinary := ((callbackSession space context.heap).prepareCall .discard (.readGlobal name) arguments).runPrefix
      context.table 2
    prepareProtectedArityFailure? space context name arguments = some (.raised (.runtime error), heap) ∧
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.protectedNullaryArityFailure_project
    space context checked prepared recorded resolved fixed noDefaults noMapping nullary live

/-- With the recorded descriptor and actual integer, both runners use the
same rejection rule, including structural faults. This is not a claim
about seed-only values that cannot project into Ordinary. -/
theorem protectedKeywordFailure_project (space : Namespace) (context : CallContext)
    {callee : String} (keyword : String) {input : Sum String Int} {closure : Function} {value : Int}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (actual : input.elim (context.heap.lookupGlobal (callbackSession space context.heap).globals)
      (some ∘ Core.Closure.Value.int) = some (.int value))
    (recorded : closure ∈ context.published) :
    protectedKeywordFailure space context callee keyword input =
      keywordPreparationFailure (Run.prepareProtectedKeywordDiscard context.table
        (callbackSession space context.heap) callee keyword input) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.protectedKeywordFailure_project
    space context keyword target actual recorded

theorem matchHandler_keywordStock_project (space : Namespace) (heap : Heap) (closure : Function)
    (keyword filter : String) (kind : Option Core.Closure.ExceptionClass)
    (visible : space.lookupGlobal filter = kind.map Value.exceptionClass) :
    let error := Core.Closure.RuntimeError.unexpectedKeyword closure keyword
    ((Run.matchHandler (callbackSession space heap) (.raised error) filter).mapError
      (fun | .raised raised => ModuleFailure.raised (.runtime raised) | _ => .unsupported)) =
        matchHandler space (.raised (.runtime error)) filter :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.matchHandler_runtimeStock_project
    space heap (.unexpectedKeyword closure keyword) filter kind visible

theorem matchHandler_arityStock_project (space : Namespace) (heap : Heap)
    (expected actual : Nat) (filter : String) (kind : Option Core.Closure.ExceptionClass)
    (visible : space.lookupGlobal filter = kind.map Value.exceptionClass) :
    let error := Core.Closure.RuntimeError.positionalArity expected actual
    ((Run.matchHandler (callbackSession space heap) (.raised error) filter).mapError
      (fun | .raised raised => ModuleFailure.raised (.runtime raised) | _ => .unsupported)) =
        matchHandler space (.raised (.runtime error)) filter :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.matchHandler_runtimeStock_project
    space heap (.positionalArity expected actual) filter kind visible

/-- A preparation failure adds no receipt. Handler selection sees the
reached writes in the existing namespace, not a reconstructed filter. -/
theorem tryCallStep_starredDiscard_preparation {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (enter : TryReached → Option ModuleFailure → ExceptionalTry.Plan (TryStep scope) →
      ExceptionalTry.Outcome TryReached ModuleFailure)
    (inactive : Bool) (active : Option ModuleFailure) (before : TryReached) (callee : String)
    (spread : Sum String Core.Module.Value) :
    let current := before.namespaceIn space
    let reached := { before with
      globals := (applyGlobalWrites current before.heap).moduleGlobals
      heap := before.heap.clearGlobalWrites }
    let failed := protectedStarredFailure current { context with heap := before.heap, escaped := before.escaped } callee spread
    tryCallStep space context enter inactive active before (.starredDiscard callee spread) =
      ⟨reached, .error failed⟩ := by simp [tryCallStepIn, tryCallLeaf, settleTryCall, finishGlobalWrites]

/-- On the failure-only path, the reached heap is read back without any
new receipt or escape authorization. -/
theorem tryCallStep_protectedArity_preparation {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (enter : TryReached → Option ModuleFailure → ExceptionalTry.Plan (TryStep scope) →
      ExceptionalTry.Outcome TryReached ModuleFailure)
    (before : TryReached) {name : String} {arguments : List Core.Module.Functions.Operand}
    {failure : ModuleFailure} {heap : Heap}
    (failed : prepareProtectedArityFailure? (before.namespaceIn space)
      { context with heap := before.heap, escaped := before.escaped } name arguments = some (failure, heap)) :
    let reached := { before with
      globals := (applyGlobalWrites (before.namespaceIn space) heap).moduleGlobals
      heap := heap.clearGlobalWrites }
    tryCallStep space context enter true none before (.flat .discard name arguments) =
      ⟨reached, .error failure⟩ := by simp [tryCallStepIn, tryCallLeaf, failed, settleTryCall, finishGlobalWrites]

/-- A failed keyword preparation settles the reached overlay but keeps all
prior receipts and leaves the escape ledger untouched. -/
theorem tryCallStep_keywordDiscard_preparation {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (enter : TryReached → Option ModuleFailure → ExceptionalTry.Plan (TryStep scope) →
      ExceptionalTry.Outcome TryReached ModuleFailure)
    (before : TryReached) (callee keyword : String) (input : Sum String Int) :
    let current := before.namespaceIn space
    let reached := { before with
      globals := (applyGlobalWrites current before.heap).moduleGlobals
      heap := before.heap.clearGlobalWrites }
    let failed := protectedKeywordFailure current { context with heap := before.heap, escaped := before.escaped }
      callee keyword input
    tryCallStep space context enter true none before (.keywordDiscard callee keyword input) =
      ⟨reached, .error failed⟩ := by simp [tryCallStepIn, tryCallLeaf, settleTryCall, finishGlobalWrites]

/-- A failed preparation does not enter the executor or issue a receipt. -/
theorem effect_starredListAssertion_failed {scope : Source.Scope} (space : Namespace) (context : CallContext)
    {callee spread : String} (lists : Core.Module.ListHeap) {error : ModuleFailure}
    (failed : prepareSeededStarredList space context callee spread = .error error) :
    effect (scope := scope) space context (.assertStarredListNone callee spread) lists =
      finishGlobalWrites space (⟨.error error, [], none⟩, context.heap) := by
  simp [effect, observeStarredListIn, failed]

theorem run_publication {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {function : TopFunction} {rest : List (Instruction scope)}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body function.ref.layout}
    (resolved : Core.Closure.Dispatch.resolve context.table function.ref = .ok definition)
    (fixed : definition.savedPositionals.isSome = false) :
    runInstructionsIn space context (.publish name function :: rest) =
      runInstructionsIn (space.bindGlobal name (.function function.closure))
        { context with published := function.closure :: context.published } rest .empty (some ⟨name, function.closure⟩) :=
  by simp [runInstructionsIn, effectWithLists, effect, CallContext.recordPublication, resolved, fixed]

theorem run_publication_saved {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {function : TopFunction} {rest : List (Instruction scope)}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body function.ref.layout}
    (resolved : Core.Closure.Dispatch.resolve context.table function.ref = .ok definition)
    (saved : definition.savedPositionals.isSome = true)
    (checked : savedDiscardProfile definition = true) :
    runInstructionsIn space context (.publish name function :: rest) =
      runInstructionsIn (space.bindGlobal name (.function function.closure))
        { context with savedPublished := function.closure :: context.savedPublished } rest .empty (some ⟨name, function.closure⟩) :=
  by simp [runInstructionsIn, effectWithLists, effect, CallContext.recordPublication, resolved, saved, checked]

theorem run_publication_savedCollector {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {function : TopFunction} {rest : List (Instruction scope)}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body function.ref.layout}
    (resolved : Core.Closure.Dispatch.resolve context.table function.ref = .ok definition)
    (saved : definition.savedPositionals.isSome = true)
    (checked : savedCollectorProfile definition = true) :
    runInstructionsIn space context (.publish name function :: rest) =
      runInstructionsIn (space.bindGlobal name (.function function.closure))
        { context with savedPublished := function.closure :: context.savedPublished } rest .empty (some ⟨name, function.closure⟩) :=
  by simp [runInstructionsIn, effectWithLists, effect, CallContext.recordPublication, resolved, saved, checked]

theorem run_publication_saved_refused {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {function : TopFunction} {rest : List (Instruction scope)}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body function.ref.layout}
    (resolved : Core.Closure.Dispatch.resolve context.table function.ref = .ok definition)
    (saved : definition.savedPositionals.isSome = true)
    (refused : savedDiscardProfile definition = false) (mixedRefused : savedCollectorProfile definition = false) :
    runInstructionsIn space context (.publish name function :: rest) =
      ⟨space, .error .unsupported, [], context.heap, Core.Module.ListHeap.empty⟩ :=
  by simp [runInstructionsIn, effectWithLists, effect, resolved, saved, refused, mixedRefused]

theorem run_publication_fault {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {function : TopFunction} {rest : List (Instruction scope)} {error : Core.Closure.Dispatch.Failure}
    (failed : Core.Closure.Dispatch.resolve context.table function.ref = .error error) :
    runInstructionsIn space context (.publish name function :: rest) =
      ⟨space, .error (.publicationFault error), [], context.heap, Core.Module.ListHeap.empty⟩ :=
  by simp [runInstructionsIn, effectWithLists, effect, failed]

theorem tupleOperand_read_failure {space : Namespace} {items : List Core.Closure.GlobalTupleItem}
    {error : Failure} (failed : items.mapM (Core.Module.SeededCall.readTupleItem space) = .error error) :
    (Core.Module.SeededCall.Operand.tuple items).eval space #v[] = .error error := by
  simp [Core.Module.SeededCall.Operand.eval, Core.Module.SeededCall.evalTupleContents,
    Core.Closure.assembleFlatTuple, failed, Except.bind, Except.map]

theorem invokeFlatCall_tuple_reference (space : Namespace) (context : CallContext)
    (destination : Core.Module.Functions.Destination) (descriptor : Core.Module.TupleDispatch.Object) :
    invokeFlatCall space context destination (.builtin .tuple) [.tupleObject descriptor] =
      (.ok ⟨.ok (.tupleObject descriptor), none⟩, context.heap) := by
  cases destination <;> simp [invokeFlatCall, invokeCall, invokeDescriptor, Core.Module.SeededCall.Request.decode,
    Core.Module.SeededCall.invokeObserved, Core.Module.SeededCall.invoke_tuple_reference]

theorem run_textSliceGuard {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (test : TextSlice.Guard) (rest : List (Instruction scope)) (lists : ListHeap) :
    runInstructionsIn space context (.textSliceGuard test :: rest) lists =
      match checkTextSliceGuard space test with
      | .ok () => runInstructionsIn space context rest lists
      | .error error => ⟨space, .error (.ofCall error), [], context.heap, lists⟩ := by
  cases checked : checkTextSliceGuard space test <;>
    simp [runInstructionsIn, effectWithLists, effect, checked, Except.map, Except.mapError]

theorem run_bindText {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name : Source.Name) (value : Core.Text) (rest : List (Instruction scope)) (lists : ListHeap) :
    runInstructionsIn space context (.bindText name value :: rest) lists =
      runInstructionsIn (space.bindGlobal name (.text value)) context rest lists := rfl

theorem run_readAssign {scope : Source.Scope} (space : Namespace) (context : CallContext)
    {name source : Source.Name} (target : GlobalReference scope name) (reference : GlobalReference scope source)
    (rest : List (Instruction scope)) (lists : ListHeap) :
    runInstructionsIn space context (.scalar (.assign name target (.read source reference)) :: rest) lists =
      match space.lookupGlobal source with
      | some value => runInstructionsIn (space.bindGlobal name value) context rest lists
      | none => ⟨space, .error (.raised (.runtime (.nameError source))), [], context.heap, lists⟩ := by
  cases found : space.lookupGlobal source <;>
    simp [runInstructionsIn, effectWithLists, effect, scalarBinding, evaluateScalar, lowerScalarOperand,
      Core.Module.SeededCall.Operand.eval, found, Except.map, Except.mapError, ModuleFailure.ofCall]

theorem effect_bindDictionary {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name : String) (display : List Core.Module.Dictionary.Entry) (lists : ListHeap) :
    let (object, heap) := context.heap.materializeDictionary display
    effect space context (.bindDictionary name display : Instruction scope) lists =
      (⟨.ok (some (name, .dictionary object)), [], none⟩, heap) := rfl

theorem effect_clearDictionary_ok {scope : Source.Scope} (space : Namespace) (context : CallContext)
    {target : Option String} {call : Core.Module.Dictionary.Clear} {heap : Heap}
    (cleared : Core.Closure.clearDictionary context.heap
      (fun name => (space.lookupGlobal name).map Value.dictionaryRead) call = .ok heap) :
    effect space context (.clearDictionary target call : Instruction scope) =
      (⟨.ok (target.map fun name => (name, .none)), [⟨call.receiver ++ ".clear", ⟨.ok .none, none⟩⟩], none⟩, heap) := by
  cases target <;> simp [effect, cleared, acceptObservation, acceptCall, Except.map, Except.mapError, Except.bind, Except.toOption]

theorem effect_clearDictionary_error {scope : Source.Scope} (space : Namespace) (context : CallContext)
    {target : Option String} {call : Core.Module.Dictionary.Clear} {error : Core.Module.Dictionary.Failure}
    (failed : Core.Closure.clearDictionary context.heap
      (fun name => (space.lookupGlobal name).map Value.dictionaryRead) call = .error error) :
    effect space context (.clearDictionary target call : Instruction scope) =
      (⟨.error (.ofCall (dictionaryFailure error)),
        [⟨call.receiver ++ ".clear", ⟨.error (dictionaryFailure error), none⟩⟩], none⟩, context.heap) := by
  simp [effect, failed, acceptObservation, Except.map, Except.mapError, Except.bind, Except.toOption]

theorem run_bindTuple_ok {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {items : List Core.Closure.GlobalTupleItem} {trackClosed : Bool} {values : List Core.Module.TupleDispatch.Element}
    {rest : List (Instruction scope)} {lists : ListHeap}
    (evaluated : Core.Module.SeededCall.evalTupleContents space items = .ok values) :
    let (value, heap) := context.heap.materializeModuleTuple items values trackClosed
    runInstructionsIn space context (.bindTuple name items trackClosed :: rest) lists =
      runInstructionsIn (space.bindGlobal name (seededValue value)) { context with heap := heap } rest lists := by
  simp [runInstructionsIn, effectWithLists, effect, evaluated]

theorem run_bindTuple_failure {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {items : List Core.Closure.GlobalTupleItem} {trackClosed : Bool} {error : Failure}
    {rest : List (Instruction scope)} {lists : ListHeap}
    (failed : Core.Module.SeededCall.evalTupleContents space items = .error error) :
    runInstructionsIn space context (.bindTuple name items trackClosed :: rest) lists =
      ⟨space, .error (.ofCall error), [], context.heap, lists⟩ := by
  simp [runInstructionsIn, effectWithLists, effect, failed]

theorem assertNot_operand_failure {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {operand : ModuleEntry.Operand scope} {error : Failure}
    (failed : evaluateScalar space false operand = .error error) :
    effect space context (.assertNot operand) = (⟨.error (.ofCall error), [], none⟩, context.heap) :=
  by simp [effect, assertOperand, failed, Except.bind, Except.map, Except.mapError]

theorem effect_assertVarNames {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (receiver : String) (needle : List UInt32) :
    effect space context (.assertVarNames receiver needle : Instruction scope) =
      (⟨(checkVarNames space context.table receiver needle).map fun _ => none, [], none⟩, context.heap) := rfl

theorem effect_assertCodeMetadata {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (field : CodeMetadata) (receiver : String) (needle : List UInt32) :
    effect space context (.assertCodeMetadata field receiver needle : Instruction scope) =
      (⟨(checkCodeMetadata space context.table field receiver needle).map fun _ => none, [], none⟩, context.heap) := rfl

/-- A projected live receiver observes the same code metadata in both runners. -/
theorem checkCodeMetadata_project (space : Namespace) (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (field : CodeMetadata) (receiver : String)
    (needle : List UInt32) (value : Value) (ordinary : Core.Closure.Value)
    (seededLookup : space.lookupGlobal receiver = some value) (projected : ordinaryValue? value = some ordinary)
    (ordinaryLookup : session.globals receiver = some ordinary) :
    checkCodeMetadata space table field receiver needle =
      match Run.checkCodeMetadata table session field receiver needle with
      | .ok () => .ok ()
      | .error .assertionError => .error (.raised (.assertionError .empty))
      | .error (.codeMetadataFault error) => .error (.codeMetadataFault error)
      | .error _ => .error .unsupported := by
  cases found : field.field.contains table ordinary needle with
  | ok member => cases member <;>
      simp only [checkCodeMetadata, Run.checkCodeMetadata, seededLookup, projected, ordinaryLookup, found] <;> rfl
  | error failure => simp only [checkCodeMetadata, Run.checkCodeMetadata, seededLookup, projected, ordinaryLookup, found]; rfl

/-- The guarded call follows the ordinary executor state. A settled
call contributes one receipt, with heap and tail behavior from that state. -/
theorem factoryOperands_iff {values : List Value} {operands : List Core.Module.Functions.Operand} :
    factoryOperands values = some operands ↔
      ∃ integers : List Int, integers.length ≤ 3 ∧ values = integers.map .int ∧
        operands = integers.map (fun value => .literal (.int value)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.factoryOperands_iff

theorem invokeFlatCall_noneFactory (space : Namespace) (context : CallContext)
    (closure : Function) (target : String) (checked : context.acceptsFactory closure 1 = true) :
    invokeFlatCall space context (.bindGlobal target) (.function closure) [.none] =
      observeFactory space (ordinaryCall space context closure [.literal .none]) := by
  simp [invokeFlatCall, factoryOperands, factoryOperand, checked]

theorem invokeFlatCall_noneFactory_refused (space : Namespace) (context : CallContext)
    (closure : Function) (target : String) (denied : context.acceptsFactory closure 1 = false) :
    invokeFlatCall space context (.bindGlobal target) (.function closure) [.none] =
      (.ok ⟨.error .unsupported, none⟩, context.heap) := by
  simp [invokeFlatCall, factoryOperands, factoryOperand, denied, invokePublishedFloat]

theorem acceptsFactory_escaped {context : CallContext} {closure : Function} {arity : Nat}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (recorded : closure ∈ context.escaped)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (slots : definition.parameters.slots.length = arity)
    (shape : factoryCode context.table closure.code 2 = true) :
    context.acceptsFactory closure arity = true := by
  have known : closure ∈ context.published ++ context.escaped := List.mem_append_right _ recorded
  simp [CallContext.acceptsFactory, CallContext.acceptsCallFrom, known, resolved, slots, shape]

theorem acceptsFactory_returnClosure {context : CallContext} {closure : Function} {arity : Nat}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    {ref : Core.Closure.CodeRef} {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot closure.code.layout}
    (recorded : closure ∈ context.published ++ context.escaped)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (slots : definition.parameters.slots.length = arity)
    (body : definition.body = .ret (.closure ref captures)) :
    context.acceptsFactory closure arity = true := by
  simp [CallContext.acceptsFactory, CallContext.acceptsCallFrom, recorded, resolved, slots,
    factoryCode, body, returnsClosure]

/-- The successful comparison does not invalidate the recorded private local. -/
theorem returnsClosure_assertStoredClosure {layout : Core.Closure.Layout}
    {forwards : Core.Closure.CodeRef → Bool} {locals : Fin layout.locals → Option Core.Closure.CodeRef}
    {slot : Fin layout.locals} {ref : Core.Closure.CodeRef}
    {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot layout}
    {expected : Core.Closure.Value} (numeric : expected.asInt?.isSome = true) :
    returnsClosure forwards (.store (.local slot) (.closure ref captures)
      (.callTo (.assertEqual expected) (.read (.local slot)) [] (.ret (.read (.local slot))))) locals = true := by
  simp [returnsClosure, numeric]

theorem returnsClosure_assertUntracked {layout : Core.Closure.Layout}
    {forwards : Core.Closure.CodeRef → Bool} {locals : Fin layout.locals → Option Core.Closure.CodeRef}
    {slot : Fin layout.locals} {expected : Core.Closure.Value} {rest : Core.Closure.Executor.Body layout}
    (untracked : locals slot = none) :
    returnsClosure forwards (.callTo (.assertEqual expected) (.read (.local slot)) [] rest) locals = false := by
  simp [returnsClosure, untracked]

/-- The assertion contributes a witness to the existing Ordinary factory
handoff. Its reached effects and success-only binding are covered by `run_factory`. -/
theorem acceptsFactory_assertStoredClosure {context : CallContext} {closure : Function} {arity : Nat}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    {slot : Fin closure.code.layout.locals} {ref : Core.Closure.CodeRef}
    {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot closure.code.layout}
    {expected : Core.Closure.Value}
    (recorded : closure ∈ context.published ++ context.escaped)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (slots : definition.parameters.slots.length = arity)
    (numeric : expected.asInt?.isSome = true)
    (body : definition.body = .store (.local slot) (.closure ref captures)
      (.callTo (.assertEqual expected) (.read (.local slot)) [] (.ret (.read (.local slot))))) :
    context.acceptsFactory closure arity = true := by
  simp [CallContext.acceptsFactory, CallContext.acceptsCallFrom, recorded, resolved, slots,
    factoryCode, body, returnsClosure_assertStoredClosure numeric]

theorem acceptsFactory_returnClosureCall {context : CallContext} {closure : Function} {arity : Nat}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    {ref : Core.Closure.CodeRef} {captures : Fin ref.layout.captures → Core.Closure.CaptureSlot closure.code.layout}
    {arguments : List (Core.Closure.Executor.Operand closure.code.layout)}
    (recorded : closure ∈ context.published ++ context.escaped)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (slots : definition.parameters.slots.length = arity)
    (body : definition.body = .returnCall (.closure ref captures) arguments)
    (bounded : arguments.length ≤ 1) (child : factoryCode context.table ref 1 = true) :
    context.acceptsFactory closure arity = true := by
  simpa [CallContext.acceptsFactory, CallContext.acceptsCallFrom, recorded, resolved, slots,
    factoryCode, body, returnsClosure, bounded] using child

theorem run_factory_unrecorded {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (unpublished : closure ∉ context.published) (unescaped : closure ∉ context.escaped)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_factory_unrecorded resolved unpublished unescaped nonTuple

theorem run_factory {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments operands : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (profile : factoryOperands values = some operands)
    (admitted : context.acceptsFactory closure operands.length = true)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      match ordinaryCall space context closure operands with
      | .finished heap (.ok (.function result)) =>
        let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target (.function result))
          { context with heap := heap.clearGlobalWrites, escaped := result :: context.escaped } rest
        { tail with calls := ⟨name, ⟨.ok (.function result), none⟩⟩ :: tail.calls }
      | .finished heap (.ok _) =>
        ⟨applyGlobalWrites space heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_factory resolved profile admitted nonTuple

theorem run_class_factory {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments operands : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)} {heap : Core.Closure.Heap}
    {definition : Core.Closure.LinkedClass}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (profile : factoryOperands values = some operands)
    (noClosure : context.acceptsFactory closure operands.length = false)
    (noTuple : context.acceptsTupleResult closure operands.length = false)
    (origin : context.classFactoryOrigin closure = .classValue)
    (finished : ordinaryCall space context closure operands = .finished heap (.ok (.linkedClass definition)))
    (live : (Core.Closure.Class.checkedLineage heap definition).isOk = true)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      let tail := runInstructionsIn ((applyGlobalWrites space heap).bindGlobal target (.linkedClass definition))
        { context with heap := heap.clearGlobalWrites } rest
      { tail with calls := ⟨name, ⟨.ok (.linkedClass definition), none⟩⟩ :: tail.calls } :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_class_factory
    resolved profile noClosure noTuple origin finished live nonTuple

theorem run_adjacentKeywordDiscard {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {value : Int} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsPublishedCall closure 1 = true) :
    runInstructionsIn space context (.adjacentKeywordDiscard name value :: rest) =
      let invocation := (callbackSession space context.heap).prepareCall .discard
        (.literal (.function closure)) [.literal (.int value)]
      match (invocation.runPrefix context.table context.fuel).2.state with
      | .finished heap (.ok result) =>
        let tail := runInstructionsIn (applyGlobalWrites space heap) { context with heap := heap.clearGlobalWrites } rest
        { tail with calls := ⟨name, ⟨.ok (seededValue result), none⟩⟩ :: tail.calls }
      | .finished heap (.error error) =>
        let failure := callbackError (applyGlobalWrites space heap) error
        ⟨applyGlobalWrites space heap, .error (.ofCall failure), [⟨name, ⟨.error failure, none⟩⟩], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .faulted heap _ fault => ⟨applyGlobalWrites space heap, .error (.directCallFault fault), [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.run_adjacentKeywordDiscard found admitted

theorem observeArgumentIn_published {space : Namespace} {context : CallContext}
    {name : String} {closure : Function}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsPublishedCall closure = true) :
    observeArgumentIn space context (.call name []) =
      let invocation := callbackInvocation space context.heap closure
      match observeDirectCall space (invocation.runPrefix context.table context.fuel).2.state with
      | (.ok observed, heap) => (observed.result.mapError .ofCall, [⟨name, observed⟩], heap)
      | (.error error, heap) => (.error error, [], heap) := by
  have recorded : closure ∈ context.published := by
    by_contra absent
    simp [CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, absent] at admitted
  simp [observeArgumentIn, observeNamedArgument, argumentObservation, invokeArgumentIn, invokePublishedArgument,
    Core.Module.SeededCall.resolveCall, Core.Module.SeededCall.Operand.eval,
    Core.Module.SeededCall.Operand.evalList, Except.bind, Except.map, found, admitted, recorded,
    factoryOperands, ordinaryCall, callbackInvocation]
  rfl

theorem observeArgumentIn_escaped {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {value : Int} {arguments : List Core.Module.Functions.Operand}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, [.int value]))
    (admitted : context.acceptsEscapedArgument closure = true)
    (ambient : context.frameBuiltins = none) :
    observeArgumentIn space context (.call name arguments) true =
      match observeDirectCall space (ordinaryCall space context closure [.literal (.int value)]) with
      | (.ok observed, heap) => (observed.result.mapError .ofCall, [⟨name, observed⟩], heap)
      | (.error error, heap) => (.error error, [], heap) := by
  simp [observeArgumentIn, observeNamedArgument, resolved, invokeArgumentIn, admitted, argumentObservation, ambient]
  rfl

theorem observeArgumentIn_escapedZero {space : Namespace} {context : CallContext}
    {name : String} {closure : Function}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsEscapedArgument closure 0 = true) :
    observeArgumentIn space context (.call name []) true =
      match observeDirectCall space (ordinaryCall space context closure []) with
      | (.ok observed, heap) => (observed.result.mapError .ofCall, [⟨name, observed⟩], heap)
      | (.error error, heap) => (.error error, [], heap) := by
  simp [observeArgumentIn, observeNamedArgument, argumentObservation, invokeArgumentIn,
    Core.Module.SeededCall.resolveCall, Core.Module.SeededCall.Operand.eval,
    Core.Module.SeededCall.Operand.evalList, Except.bind, Except.map, found,
    admitted]
  rfl

/-- A live escaped nullary callee uses one Ordinary invocation. The
module comparison receives its result, receipts, and actual reached heap. -/
theorem effect_escapedNumericAssertion {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {expected : Core.Closure.Value}
    (found : space.lookupGlobal name = some (.function closure))
    (admitted : context.acceptsEscapedArgument closure 0 = true)
    (numeric : expected.asInt?.isSome = true)
    (noDecorations : context.decorated = []) :
    effect space context (.assertCall (scope := scope) ⟨.call name [], .equal (.literal expected)⟩) =
      finishGlobalWrites space (settleCallAssertion space context ⟨.call name [], .equal (.literal expected)⟩
        (argumentObservation name (observeDirectCall space (ordinaryCall space context closure [])))) := by
  unfold effect observeCallAssertionIn
  simp only [observeDecoratedAssertion?, noDecorations, List.isEmpty_nil, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, escapedNumericAssertion, numeric, Bool.true_and]
  rw [observeArgumentIn_escapedZero found admitted]
  cases observeDirectCall space (ordinaryCall space context closure []) with
  | mk observed heap => cases observed <;> rfl

theorem decorationReadback_failure (space : Namespace) (context : CallContext)
    (error : Core.Closure.RuntimeError) (reached : DecoratedDefinition.Reached) :
    (decorationReadback space context (.error (.raised error) reached)).1 =
      .error (.ofCall (decorationError space context reached.heap error)) := rfl

/-- The comparison is not evaluated after an earlier call error, fault or cutoff. -/
theorem settleCallAssertion_error (space : Namespace) (context : CallContext) (plan : CallAssertionPlan)
    (error : ModuleFailure) (calls : List CallEvent) (heap : Core.Closure.Heap) :
    settleCallAssertion space context plan (.error error, calls, heap) = (⟨.error error, calls, none⟩, heap) := rfl

/-- On the shared scalar domain the Seeded continuation uses the very same
comparison as the Ordinary `scalarEquality` operand. -/
theorem settleCallAssertion_scalarSuccess (space : Namespace) (context : CallContext) (name : String)
    (left right : Core.Module.Value) (calls : List CallEvent) (heap : Core.Closure.Heap) :
    settleCallAssertion space context ⟨.call name [], .equal (.literal (Run.embed right))⟩
        (.ok (seededValue (Run.embed left)), calls, heap) =
      let compared := ((Run.embed left).compareScalar (Run.embed right)).map seededValue |>.mapError (fun _ => ModuleFailure.unsupported)
      let checked := compared.bind fun value => (assertTruthAs true value heap).mapError ModuleFailure.ofCall
      (⟨checked.map (fun _ => none), calls, none⟩, heap) := by
  cases left <;> cases right <;> rfl

/-- Keeping a write overlay between phases has the same live reads as
Ordinary phase settlement, even when a later write shadows an earlier one. -/
theorem chainedLookup_overlay (session : Core.Module.Functions.Session) (heap : Heap)
    (newer : List (String × Core.Closure.Value)) (name : String) :
    ({ heap with globalWrites := newer ++ heap.globalWrites } : Heap).lookupGlobal session.globals name =
      ({ heap with globalWrites := newer } : Heap).lookupGlobal
        (Core.Module.Functions.reachedSession session.globals heap session.lists session.classBuilder).globals name := by
  simp [Heap.lookupGlobal, Core.Module.Functions.reachedSession, Option.or_assoc]

/-- The reached lookup uses the same overlay as an Ordinary global read. -/
theorem invokeChainedFactory_checked {space : Namespace} {context : CallContext}
    {name : String} {factory : Function}
    (live : context.heap.lookupGlobal (callbackSession space context.heap).globals name = some (.function factory))
    (admitted : context.acceptsFactory factory 0 = true) :
    invokeChainedFactory space context name = observeFactory space (ordinaryCall space context factory []) := by
  simp [invokeChainedFactory, live, admitted]

/-- The second call uses the very descriptor and heap returned by the first.
Its Ordinary binder observes the nullary call with no change of namespace. -/
theorem observeChainedNullaryIn_returned {space : Namespace} {context : CallContext}
    {name : String} {factory callee : Function} {heap : Heap}
    (live : context.heap.lookupGlobal (callbackSession space context.heap).globals name = some (.function factory))
    (admitted : context.acceptsFactory factory 0 = true)
    (returned : ordinaryCall space context factory [] = .finished heap (.ok (.function callee))) :
    observeChainedNullaryIn space context name =
      let (value, calls, reached) := reachedArgument (name ++ "()") space
        (ordinaryCall space { context with heap } callee [])
      (value, ⟨name, ⟨.ok (.function callee), none⟩⟩ :: calls, reached) := by
  simp [observeChainedNullaryIn, invokeChainedFactory_checked live admitted, returned,
    observeFactory, observeDirectCall, observeDirectCallWith, argumentObservation, seededValue, Except.map, Except.mapError]

/-- The immediate callee uses the exact nullary executor path previously
used for an escaped argument, but the live receipt authorizes it locally. -/
theorem reachedArgument_agreesEscaped {space : Namespace} {context : CallContext}
    {name : String} {callee : Function}
    (admitted : context.acceptsEscapedArgument callee 0 = true)
    (state : Core.Closure.Executor.State)
    (execution : ordinaryCall space context callee [] = state) :
    let (result, calls, heap) := reachedArgument name space state
    (result.map seededValue, calls, heap) =
      argumentObservation name (invokeArgumentIn space context true (.function callee) []) := by
  simp only [← execution, invokeArgumentIn, admitted, Bool.true_and, ite_true]
  generalize ordinaryCall space context callee [] = reached
  cases reached with | finished _ result => cases result <;> rfl | _ => rfl

/-- Failures in the condition do not look up the message factory. -/
theorem settleChainedMessageIn_error (space : Namespace) (context : CallContext)
    (expected : Core.Closure.Value) (message : String) (error : ModuleFailure)
    (calls : List CallEvent) (heap : Heap) :
    settleChainedMessageIn space context expected message (.error error, calls, heap) =
      (⟨.error error, calls, none⟩, heap) := rfl

theorem settleChainedMessageIn_true (space : Namespace) (context : CallContext)
    (value expected : Core.Closure.Value) (message : String) (calls : List CallEvent) (heap : Heap)
    (compared : value.compareScalar expected = .ok (.bool true)) :
    settleChainedMessageIn space context expected message (.ok value, calls, heap) =
      (⟨.ok none, calls, none⟩, heap) := by simp [settleChainedMessageIn, compared]

theorem settleChainedMessageIn_false (space : Namespace) (context : CallContext)
    (value expected : Core.Closure.Value) (message : String) (calls : List CallEvent) (heap : Heap)
    (compared : value.compareScalar expected = .ok (.bool false)) :
    settleChainedMessageIn space context expected message (.ok value, calls, heap) =
      settleReachedMessage calls (observeChainedNullaryIn space { context with heap } message) := by
  simp [settleChainedMessageIn, compared]

theorem effect_chainedNumericMessage {scope : Source.Scope} (space : Namespace) (context : CallContext)
    (name message : String) (expected : Core.Closure.Value) (numeric : expected.asInt?.isSome = true) :
    effect space context (.assertChainedMessage (scope := scope) ⟨.chainedNullary name, .equal (.literal expected)⟩ message) =
      finishGlobalWrites space (settleChainedMessageIn space context expected message
        (observeChainedNullaryIn space context name)) := by
  simp [effect, observeChainedMessageIn, numeric]

theorem settleReachedMessage_error (prior later : List CallEvent) (error : ModuleFailure) (heap : Heap) :
    settleReachedMessage prior (.error error, later, heap) =
      (⟨.error error, prior ++ later, none⟩, heap) := rfl

/-- Both runners classify the same reached argument, including an explicit
None and an actual live object, without formatting the payload. -/
theorem reachedMessageFailure_ordinary {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (value : Core.Closure.Value) (rest : List (Instruction scope)) :
    (match Run.settleChainedAssertion .message rest ⟨.returned value, session⟩ with
      | .finished _ (.raised error) => some (ModuleFailure.raised (.runtime error))
      | .finished _ (.executorFault fault) => some (.directCallFault fault)
      | _ => none) = some (reachedMessageFailure value session.heap) := by
  cases payload : value.assertionArgument? session.heap <;>
    simp [Run.settleChainedAssertion, reachedMessageFailure, payload]

theorem invokePublishedArgument_admitted {space : Namespace} {context : CallContext}
    {closure : Function} {operands : List Core.Module.Functions.Operand} {values : List Value}
    (published : closure ∈ context.published) (bounded : factoryOperands values = some operands) :
    invokePublishedArgument space context closure values =
      observeDirectCall space (ordinaryCall space context closure operands) := by
  simp [invokePublishedArgument, published, bounded]

theorem invokePublishedArgument_unrecorded (space : Namespace) (context : CallContext)
    (closure : Function) (values : List Value) (unrecorded : closure ∉ context.published) :
    invokePublishedArgument space context closure values =
      (.ok ⟨.error .unsupported, none⟩, context.heap) := by
  simp [invokePublishedArgument, unrecorded]

theorem observeArgumentIn_resolutionFailure {space : Namespace} {context : CallContext}
    {allowClosureCalls : Bool} {name : String} {arguments : List Core.Module.Functions.Operand}
    {error : Failure}
    (ambient : context.frameBuiltins = none)
    (failed : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .error error) :
    observeArgumentIn space context (.call name arguments) allowClosureCalls =
      (.error (.ofCall error), [⟨name, ⟨.error error, none⟩⟩], context.heap) := by
  simp [observeArgumentIn, observeNamedArgument, ambient, failed, argumentObservation, Except.mapError]

theorem textSliceOperand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Heap) (frame : Core.Closure.Frame layout)
    (receiver : Core.Text) (bounds : Core.SliceBounds) :
    (lowerCallOperand (.textSlice receiver bounds)).eval space #v[] =
      (((Core.Module.Functions.Operand.textSlice receiver bounds).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  cases sliced : receiver.slice? bounds <;>
    simp [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
      Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
      Core.Closure.Executor.Operand.evalWith, Core.Closure.Executor.withHeap, Core.Closure.Executor.preparationResult, sliced, Except.map, Except.mapError, seededValue]

theorem observeArgumentIn_textSlice {space : Namespace} {context : CallContext}
    {receiver result : Core.Text} {bounds : Core.SliceBounds} (allowEscaped : Bool)
    (sliced : receiver.slice? bounds = some result) :
    observeArgumentIn space context (.scalar (.textSlice receiver bounds)) allowEscaped =
      (.ok (.text result), [], context.heap) := by
  simp [observeArgumentIn, lowerCallOperand, Core.Module.SeededCall.Operand.eval, sliced, Except.mapError]

theorem observeArgumentIn_textSlice_zero {space : Namespace} {context : CallContext}
    (receiver : Core.Text) {bounds : Core.SliceBounds} (allowEscaped : Bool) (zero : bounds.step = some 0) :
    observeArgumentIn space context (.scalar (.textSlice receiver bounds)) allowEscaped =
      (.error (.raised (.runtime .zeroSliceStep)), [], context.heap) := by
  simp [observeArgumentIn, lowerCallOperand, Core.Module.SeededCall.Operand.eval,
    Core.Text.slice_zero receiver bounds zero, Except.mapError, ModuleFailure.ofCall]

theorem argumentObservation_tuple (space : Namespace) (name : String) (heap : Heap)
    (items : List Core.Module.TupleDispatch.Element) :
    argumentObservation name (observeDirectCall space (.finished heap (.ok (.tuple items)))) =
      (.ok (.returnedTuple items), [⟨name, ⟨.ok (.returnedTuple items), none⟩⟩], heap) := rfl

theorem settlePositionalNoneObservation_return (space : Namespace) (name : String) (heap : Heap) :
    settlePositionalNoneObservation name (observeDirectCall space (.finished heap (.ok .none))) =
      (⟨.ok none, [⟨name, ⟨.ok .none, none⟩⟩], none⟩, heap) := rfl

theorem settlePositionalNoneObservation_nonNone (space : Namespace) (name : String) (heap : Heap) (value : Int) :
    settlePositionalNoneObservation name (observeDirectCall space (.finished heap (.ok (.int value)))) =
      (⟨.error (.raised (.assertionError .empty)), [⟨name, ⟨.ok (.int value), none⟩⟩], none⟩, heap) := rfl

theorem argumentObservation_fault (space : Namespace) (name : String) (heap : Heap)
    (stack : Core.Closure.Executor.Stack) (fault : Fault) :
    argumentObservation name (observeDirectCall space (.faulted heap stack fault)) =
      (.error (.directCallFault fault), [], heap) := rfl

theorem observeArgumentsIn_stop {space : Namespace} {context : CallContext} {allowEscaped : Bool}
    {argument : Argument} {rest : List Argument} {error : ModuleFailure} {calls : List CallEvent} {heap : Heap}
    (failed : observeArgumentIn space context argument allowEscaped = (.error error, calls, heap)) :
    observeArgumentsIn space context (argument :: rest) allowEscaped = (.error error, calls, heap) := by
  simp [observeArgumentsIn, failed]

theorem observeArgumentsIn_next {space : Namespace} {context : CallContext} {allowEscaped : Bool}
    {argument : Argument} {rest : List Argument} {value : Value} {calls : List CallEvent} {heap : Heap}
    (first : observeArgumentIn space context argument allowEscaped = (.ok value, calls, heap)) :
    observeArgumentsIn space context (argument :: rest) allowEscaped =
      let (values, later, residual) := observeArgumentsIn (applyGlobalWrites space heap) { context with heap } rest allowEscaped
      (values.map (value :: ·), calls ++ later, residual) := by
  simp [observeArgumentsIn, first]

theorem observeNestedCallIn_missing {space : Namespace} {context : CallContext}
    {destination : Core.Module.Functions.Destination} {name : String} {arguments : List Argument}
    (missing : space.lookupGlobal name = none) :
    observeNestedCallIn space context destination name arguments =
      (⟨.error (.raised (.runtime (.nameError name))), [], none⟩, context.heap) := by
  simp [observeNestedCallIn, missing]

theorem observeNestedCallIn_failedArguments {space : Namespace} {context : CallContext}
    {destination : Core.Module.Functions.Destination} {name : String} {callee : Value}
    {arguments : List Argument} {error : ModuleFailure} {calls : List CallEvent} {heap : Heap}
    (found : space.lookupGlobal name = some callee)
    (failed : observeArgumentsIn space context arguments (allowsEscapedArgument destination callee) =
      (.error error, calls, heap)) :
    observeNestedCallIn space context destination name arguments = (⟨.error error, calls, none⟩, heap) := by
  simp [observeNestedCallIn, observeRemainingCallIn, found, failed]

theorem observeArgumentIn_dictionaryDisplay (space : Namespace) (context : CallContext)
    (display : List Core.Module.Dictionary.Entry) (allowEscaped : Bool) :
    let (object, reached) := context.heap.materializeDictionary display
    observeArgumentIn space context (.dictionaryDisplay display) allowEscaped =
      (.ok (.dictionary object), [], reached) := rfl

theorem invokeDescriptor_dictionaryEqual (heap : Heap) (left right : Core.Module.Dictionary.Object)
    {lhs rhs : List Core.Module.Dictionary.Entry}
    (leftLive : heap.dictionaryEntries? left = some lhs) (rightLive : heap.dictionaryEntries? right = some rhs) :
    invokeDescriptor heap (.helper .assertEqual) [.dictionary left, .dictionary right] =
      (⟨if Core.Module.Dictionary.equalContents lhs rhs then .ok .none
        else .error (.raised (.assertionError (.dictionaryPair lhs rhs))), none⟩, heap) := by
  by_cases equal : Core.Module.Dictionary.equalContents lhs rhs = true <;>
    simp [invokeDescriptor, Core.Module.SeededCall.assertDictionaryEqual,
      Core.Closure.Heap.compareDictionaries, leftLive, rightLive, equal]

theorem observeNestedCallIn_settledArguments {space : Namespace} {context : CallContext}
    {destination : Core.Module.Functions.Destination} {name : String} {callee : Value}
    {arguments : List Argument} {values : List Value} {calls : List CallEvent} {heap : Heap}
    (found : space.lookupGlobal name = some callee)
    (ordinary : arguments.any Argument.isIteratorArgument = false)
    (evaluated : observeArgumentsIn space context arguments (allowsEscapedArgument destination callee) =
      (.ok values, calls, heap)) :
    observeNestedCallIn space context destination name arguments =
      match invokeNestedTarget (applyGlobalWrites space heap) { context with heap } callee values with
      | (.ok result, residual) =>
        let outer := acceptObservation destination name result residual
        ({ outer with calls := calls ++ outer.calls }, residual)
      | (.error error, residual) => (⟨.error error, calls, none⟩, residual) := by
  simp [observeNestedCallIn, observeRemainingCallIn, found, ordinary, evaluated]
  rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
