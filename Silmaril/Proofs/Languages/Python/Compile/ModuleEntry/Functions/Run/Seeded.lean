module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded.Defs
public import Silmaril.Languages.Python.Core.Module.SeededCall.Thms
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
import Silmaril.Languages.Python.Core.Closure.Call.PositionalDefaults.Thms

public section

namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded

open Silmaril.Languages.Python.Core.Module.SeededCall (Failure Namespace Value)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
  (Argument Instruction expandStarredList prepareExpandedStarredCall prepareStarredListAssertion
    prepareStarredCall isStarredListNone prepareProtectedStarredDiscard protectedStarredNonList
    protectedStarredNonListWith positionalIntOperands embed)
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
open Silmaril.Languages.Python
open Silmaril.Languages.Python.Core.Closure (Function)

private theorem seededIntActuals (space : Namespace) (actuals : List Int) :
    Core.Module.SeededCall.Operand.evalList space #v[] ((positionalIntOperands actuals).map lowerCallOperand) =
      .ok (actuals.map Value.int) := by
  induction actuals with
  | nil => rfl
  | cons value rest ih =>
    simp [positionalIntOperands] at ih
    simp [positionalIntOperands, lowerCallOperand, Core.Module.SeededCall.Operand.evalList,
      Core.Module.SeededCall.Operand.eval, Except.bind, Except.map, ih]

theorem resolvePositionalNoneInputs (space : Namespace) (name : String) (actuals : List Int) :
    Core.Module.SeededCall.resolveCall space #v[] (.global name)
      ((positionalIntOperands actuals).map lowerCallOperand) =
      match space.lookupGlobal name with
      | none => .error (.raised (.runtime (.nameError name)))
      | some callee => .ok (callee, actuals.map Value.int) := by
  cases lookup : space.lookupGlobal name <;>
    simp [Core.Module.SeededCall.resolveCall, Core.Module.SeededCall.Operand.eval, lookup,
      seededIntActuals, Except.bind, Except.map]

private theorem lookupFilteredOther (bindings : Core.Module.SeededCall.Bindings) {query name : String}
    (other : query ≠ name) :
    Core.Module.SeededCall.lookupBinding (bindings.filter (fun entry => entry.1 != name)) query =
      Core.Module.SeededCall.lookupBinding bindings query := by
  induction bindings with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    by_cases same : key = name
    · subst key
      simpa [Core.Module.SeededCall.lookupBinding, other] using ih
    · simp only [Core.Module.SeededCall.lookupBinding] at ih ⊢
      simp [same]
      by_cases found : query = key <;> simp [found, ih]

private theorem lookupBindOther (space : Namespace) {query name : String} (value : Value) (other : query ≠ name) :
    (space.bindGlobal name value).lookupGlobal query = space.lookupGlobal query := by
  unfold Namespace.lookupGlobal Namespace.bindGlobal
  rw [show Core.Module.SeededCall.lookupBinding ((name, value) ::
      space.moduleGlobals.filter (fun entry => entry.1 != name)) query =
        Core.Module.SeededCall.lookupBinding space.moduleGlobals query by
    simpa [Core.Module.SeededCall.lookupBinding, other] using lookupFilteredOther space.moduleGlobals other]

private theorem lookupWrites (writes : List (String × Core.Closure.Value)) (space : Namespace) (name : String) :
    let replay := writes.foldr (fun (key, value) reached => reached.bindGlobal key (seededValue value)) space
    replay.builtins = space.builtins ∧
    replay.lookupGlobal name = ((writes.findSome? fun (key, value) => if name = key then some value else none).map
      seededValue).orElse (fun _ => space.lookupGlobal name) := by
  induction writes with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    obtain ⟨key, value⟩ := head
    obtain ⟨builtins, lookup⟩ := ih
    constructor
    · exact builtins
    · by_cases same : name = key
      · subst key
        simp [Namespace.lookup_bindGlobal_same]
      · simpa [lookupBindOther _ _ same, same] using lookup

/-- Replaying the live write overlay preserves the selected function, not
only the lookup success bit. No arbitrary value round-trip is assumed. -/
theorem collectorLookup_project (space : Namespace) (heap : Core.Closure.Heap)
    (name : String) (closure : Function)
    (selected : (applyGlobalWrites space heap).lookupGlobal name = some (.function closure)) :
    heap.lookupGlobal (callbackSession space heap).globals name = some (.function closure) := by
  have ⟨builtins, lookup⟩ := lookupWrites heap.globalWrites space name
  have rendered : (applyGlobalWrites space heap).lookupGlobal name =
      ((heap.globalWrites.findSome? fun (key, value) => if name = key then some value else none).map
        seededValue).orElse (fun _ => space.lookupGlobal name) := by
    unfold applyGlobalWrites
    rw [← builtins]
    exact lookup
  rw [rendered] at selected
  unfold Core.Closure.Heap.lookupGlobal
  cases seen : heap.globalWrites.findSome? (fun (key, value) => if name = key then some value else none) with
  | none =>
    simp [seen] at selected
    simp [callbackSession, selected, ordinaryValue?]
  | some value =>
    simp [seen] at selected ⊢
    cases value <;> simp [seededValue] at selected ⊢
    exact selected

private theorem intFactoryOperands (actuals : List Int) (bound : actuals.length ≤ 3) :
    factoryOperands (actuals.map Value.int) = some (positionalIntOperands actuals) := by
  unfold factoryOperands
  simp only [List.length_map, bound, ite_true]
  clear bound
  induction actuals with
  | nil => rfl
  | cons value rest ih => simp [factoryOperand, positionalIntOperands, List.mapM_cons, ih]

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
      some (session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)) := by
  simp [prepareDirectCollector?, published, notSaved, owned, captures, tuple, resolved, profile, checked,
    intFactoryOperands actuals bound, Option.bind, pure]

theorem collectorFrame_lookup (space : Namespace) (context : CallContext) (reached : Core.Closure.Heap)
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
        then .raised (.runtime (.nameError name)) else .unsupported) := by
  have readback : collectorFrameRead space context.heap entries name = collectorFrameRead space reached entries name := by
    unfold collectorFrameRead
    split
    · rfl
    · cases Core.Module.Dictionary.namespaceLookup entries (Core.Closure.Class.attributeKey name) with
      | none => rfl
      | some value => cases value <;> rfl
  dsimp only
  constructor
  · simp only [collectorSession?, captured, before]
    rfl
  · constructor
    · unfold Core.Closure.Heap.lookupGlobal
      simp only [readback]
      cases reached.globalWrites.findSome? (fun (key, value) => if name = key then some value else none) <;> rfl
    · simp only [collectorError, captured, after]

theorem collectorFrame_unwitnessed (space : Namespace) (context : CallContext) (closure : Function)
    (actuals : List Value) (object : Core.Module.Dictionary.Object) (captured : context.frameBuiltins = some object)
    (unwitnessed : context.heap.namespaceDictionaryEntries? object = none) :
    prepareDirectCollector? space context closure actuals = none := by
  have absent : collectorSession? space context = none := by
    simp only [collectorSession?, captured, unwitnessed]
    rfl
  simp only [prepareDirectCollector?, absent]
  repeat' first | rfl | split
  cases factoryOperands actuals <;> rfl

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
    (finite.1, finite.2.project, settle finite.2.project) = (ordinary.1, ordinary.2.state, settle ordinary.2.state) := by
  cases session with
  | mkWithLists globals heap₀ cache builder =>
    dsimp only at sameHeap
    subst heap₀
    exact congrArg (fun p => (p.1, p.2, finishGlobalWrites space
      (settleStarredListIn (reachedArgumentWith name (collectorError space context) p.2))))
      (Core.Closure.Finite.Executor.runPrefixWith_project rows globals builder fuel _)

private theorem collectIntScalars (actuals : List Int) :
    (actuals.map Core.Closure.Value.int).mapM Core.Closure.Value.scalar? = some (actuals.map Core.Module.Value.int) := by
  induction actuals with
  | nil => rfl
  | cons value rest ih => simp [Core.Closure.Value.scalar?, List.mapM_cons, ih]

/-- The existing ordinary binder writes the actual packed tuple, with no
parallel materialization in the Seeded adapter. -/
theorem directCollector_bindInts (closure : Function)
    (definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout)
    (heap : Core.Closure.Heap) (actuals : List Int) (bound : actuals.length ≤ 3)
    (slot : Fin closure.code.layout.locals) (slots : definition.parameters.slots = [.local slot])
    (collector : definition.collectPositionals = true) (captures : closure.code.layout.captures = 0) :
    let packed := Core.Closure.Dispatch.packPositionals heap (.flat (actuals.map Core.Module.TupleDispatch.Element.int))
    (Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int) heap).map
      (fun entered => (entered.1, entered.2.locals slot)) =
      .ok ((closure.freshFrame packed.2).1, some packed.1) := by
  have noCaptures : closure.captures.toList = [] :=
    List.length_eq_zero_iff.mp (by simp [captures])
  have arity : actuals.length ≤ 16 := by omega
  have scalars : actuals.mapM (fun value => (Core.Closure.Value.int value).scalar?) =
      some (actuals.map Core.Module.Value.int) := by simpa [Function.comp_def] using collectIntScalars actuals
  simp [Core.Closure.Dispatch.bindDefinition, Core.Closure.Dispatch.prepareInputs, Core.Closure.Call.firstDangling,
    noCaptures, collector, slots, arity, Core.Closure.Dispatch.Positionals.check?, scalars,
    List.map_map, Function.comp_def, Core.Closure.Call.bindPositional, Core.Closure.Call.writeArguments,
    Core.Closure.ParameterSlot.slot, Core.Closure.Frame.write, Except.bind, Except.map]
  exact ⟨rfl, rfl⟩

section CollectorTrace

open Core.Closure.Executor

private def resultHeap {ε σ α : Type} : EStateM.Result ε σ α → σ
  | .ok _ reached | .error _ reached => reached

@[simp] private theorem resultHeap_withHeap {σ α : Type} (heap : σ) (r : Except Core.Closure.Failure α) :
    resultHeap (withHeap heap r) = heap := by cases r <;> rfl

private theorem resultHeap_bind {ε σ α β : Type} (heap : σ) (f : EStateM ε σ α) (next : α → EStateM ε σ β)
    (first : resultHeap (f heap) = heap) (rest : ∀ x, resultHeap (next x heap) = heap) :
    resultHeap ((f >>= next) heap) = heap := by
  change resultHeap (match f heap with
    | .ok value reached => next value reached
    | .error error reached => .error error reached) = heap
  cases h : f heap with
  | ok value reached => simp [h, resultHeap] at first; subst reached; exact rest value
  | error error reached => simp [h, resultHeap] at first; exact first

private theorem collectorOperand_heap {layout : Core.Closure.Layout} (globals : GlobalLookup)
    (frame : Core.Closure.Frame layout) (value : Operand layout) (allowed : collectorOperand value = true)
    (heap : Core.Closure.Heap) : resultHeap (value.prepareIn globals heap frame) = heap := by
  induction value with
  | literal value => rfl
  | read slot => simp [Operand.prepareIn, Operand.evalWith, readHeap]
  | readGlobal name => simp [Operand.prepareIn, Operand.evalWith, readHeap]
  | eqInt left right => simp [Operand.prepareIn, Operand.evalWith, readHeap]
  | tupleLen callee actual =>
    simp only [Operand.prepareIn, Operand.evalWith, evalTupleLen, evalPreparedWith, prepareCall, readHeap,
      prepareArguments, PreparedArgument.evalWith]
    cases callee.evalIn globals (Preparation.ordinary.project heap) frame with
    | error failure => rfl
    | ok value =>
      simp only [withHeap]
      cases actual.evalIn globals (Preparation.ordinary.project heap) frame with
      | error failure => rfl
      | ok argument =>
        change resultHeap (withHeap heap (invokeTupleLen (Preparation.ordinary.project heap) value [argument])) = heap
        exact resultHeap_withHeap _ _
  | binaryInt op left right ihl ihr =>
    cases op <;> simp [collectorOperand] at allowed
    simp only [Operand.prepareIn, Operand.evalWith]
    apply resultHeap_bind _ _ _ (ihl allowed.1)
    intro lhs
    apply resultHeap_bind _ _ _ (ihr allowed.2)
    intro rhs
    simp
  | tupleIndex left right ihl ihr | stockEquality negated left right ihl ihr =>
    simp [collectorOperand] at allowed
    simp only [Operand.prepareIn, Operand.evalWith]
    apply resultHeap_bind _ _ _ (ihl allowed.1)
    intro lhs
    apply resultHeap_bind _ _ _ (ihr allowed.2)
    intro rhs
    simp [readHeap]
  | _ => simp [collectorOperand] at allowed

private theorem nativeIntArguments {layout : Core.Closure.Layout} (session : Core.Module.Functions.Session)
    (frame : Core.Closure.Frame layout) (actuals : List Int) :
    evalArgumentsIn session.globals session.heap frame
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
        .ok (actuals.map Core.Closure.Value.int) session.heap := by
  induction actuals with
  | nil => rfl
  | cons value rest ih =>
    simp only [evalArgumentsIn] at ih ⊢
    simp [positionalIntOperands] at ih
    simp [positionalIntOperands, Core.Module.Functions.Operand.lower, prepareArguments, Operand.evalWith,
      pure, EStateM.pure, ih]

/-- A successful checked binder produces the only entry event and installs
its actual reached frame and heap. -/
private theorem directCollector_enter (session : Core.Module.Functions.Session) (table : CodeTable) (closure : Function)
    (actuals : List Int) (definition : Core.Closure.Dispatch.Definition Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout)
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int)
      session.heap = .ok environment) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let slot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let caller : Core.Closure.Call.Saved Continuation := ⟨_, frame, some (.store slot, .ret (.read slot))⟩
    let invocation := session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)
    let reached := invocation.runPrefix table 1
    (reached.1, reached.2.state) = ([.enter (.function closure)], .running environment.1 environment.2 definition.body [caller]) := by
  dsimp only
  simp only [Core.Module.Functions.Session.prepareCall, Core.Module.Functions.Invocation.runPrefix,
    runPrefixWith, advanceWith, Core.Module.Functions.Operand.lower, invoke]
  rw [show evalCallIn session.globals session.heap
      (⟨fun _ => none, Fin.elim0, Fin.elim0⟩ : Core.Closure.Frame ⟨1, 0, 0⟩) (.literal (.function closure))
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
        .ok (.function closure, actuals.map Core.Closure.Value.int) session.heap by
    have evaluated := nativeIntArguments session
      (⟨fun _ => none, Fin.elim0, Fin.elim0⟩ : Core.Closure.Frame ⟨1, 0, 0⟩) actuals
    simp only [evalArgumentsIn] at evaluated
    simp [evalCallIn, evalCallWith, prepareCall, Operand.evalWith, pure, EStateM.pure, evaluated]]
  simp [Core.Closure.Value.nativeCallable?, Core.Closure.Dispatch.dispatch, resolved, bound, enter]

private def storeReturnSafe (caller : Core.Closure.Call.Saved Continuation) : Bool :=
  match caller.continuation with
  | some (.store (.local _), next) => collectorBody next
  | _ => false

private def collectorRestSafe : State → Prop
  | .running _ _ body stack => collectorBody body = true ∧ stack.all storeReturnSafe = true
  | .delivering _ stack _ => stack.all storeReturnSafe = true
  | .receiving _ caller stack _ => storeReturnSafe caller = true ∧ stack.all storeReturnSafe = true
  | .finished .. | .faulted .. => True

private def notEntry : Event → Bool
  | .enter _ => false
  | _ => true

private def safeStep (transition : Transition) : Prop :=
  transition.1.toList.all notEntry = true ∧ collectorRestSafe transition.2

private theorem collectorFail_safe (heap : Core.Closure.Heap) (stack : Stack)
    (stackOK : stack.all storeReturnSafe = true) (failure : Core.Closure.Failure) :
    safeStep (fail heap stack failure) := by
  cases failure <;> simp [safeStep, fail, fault, collectorRestSafe, notEntry, stackOK]

private theorem collectorResumeStore_safe {layout : Core.Closure.Layout} (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (destination : Core.Closure.Slot layout)
    (value : Core.Closure.Value) (next : Body layout) (stack : Stack)
    (nextOK : collectorBody next = true) (stackOK : stack.all storeReturnSafe = true) :
    safeStep (resumeStore heap frame destination value next stack) := by
  unfold resumeStore
  split
  · simp [safeStep, collectorRestSafe, nextOK, stackOK]
  · exact collectorFail_safe heap stack stackOK _

private theorem collectorRunStep_safe {layout : Core.Closure.Layout} (table : CodeTable)
    (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout) (body : Body layout) (stack : Stack)
    (bodyOK : collectorBody body = true) (stackOK : stack.all storeReturnSafe = true) :
    ∀ step, advanceWith table globals builder (.running heap frame body stack) = some step → safeStep step := by
  intro step advance
  cases body <;> try simp [collectorBody] at bodyOK
  case ret value =>
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    split
    · simp [safeStep, collectorRestSafe, stackOK]
    · exact collectorFail_safe _ stack stackOK _
  case store destination value next =>
    cases destination <;> simp [collectorBody] at bodyOK
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    split
    · exact collectorResumeStore_safe _ _ _ _ next stack bodyOK.2 stackOK
    · exact collectorFail_safe _ stack stackOK _
  case storeGlobal name value next =>
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    split
    · simp [safeStep, collectorRestSafe, bodyOK.2, stackOK]
    · exact collectorFail_safe _ stack stackOK _
  case assert value next =>
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    split
    · split <;> simp [safeStep, collectorRestSafe, bodyOK.2, stackOK]
    · exact collectorFail_safe _ stack stackOK _
  case tryExcept plan next =>
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    unfold afterTry
    split
    · simp [safeStep, collectorRestSafe, bodyOK.1, stackOK]
    · exact collectorFail_safe _ stack stackOK _

private theorem collectorStep_safe (table : CodeTable) (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    {state : State} (safe : collectorRestSafe state) {step : Transition}
    (advance : advanceWith table globals builder state = some step) : safeStep step := by
  cases state with
  | running heap frame body stack => exact collectorRunStep_safe table globals builder heap frame body stack safe.1 safe.2 step advance
  | delivering heap stack result =>
    cases stack with
    | nil =>
      simp only [advanceWith, Core.Closure.Call.finish, Option.some.injEq] at advance
      subst step
      simp [safeStep, collectorRestSafe, notEntry]
    | cons caller rest =>
      simp only [advanceWith, Core.Closure.Call.finish, Option.some.injEq] at advance
      subst step
      simpa [safeStep, collectorRestSafe, notEntry] using safe
  | receiving heap caller stack result =>
    obtain ⟨callerOK, stackOK⟩ := safe
    cases h : caller.continuation with
    | none => simp [storeReturnSafe, h] at callerOK
    | some pair =>
      rcases pair with ⟨destination, next⟩
      unfold storeReturnSafe at callerOK
      rw [h] at callerOK
      cases destination <;> try contradiction
      rename_i destination
      cases destination <;> try contradiction
      cases result with
      | ok value =>
        simp [advanceWith, receive, h] at advance
        subst step
        exact collectorResumeStore_safe heap _ _ value next stack callerOK stackOK
      | error error =>
        simp only [advanceWith, receive, h, Option.some.injEq] at advance
        subst step
        simpa [safeStep, collectorRestSafe] using stackOK
  | finished | faulted => simp [advanceWith] at advance

private theorem collectorSafePrefix (table : CodeTable) (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    (fuel : Nat) (state : State) (safe : collectorRestSafe state) :
    (runPrefixWith table globals builder fuel state).1.all notEntry = true := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    rw [runPrefixWith]
    cases h : advanceWith table globals builder state with
    | none => rfl
    | some step =>
      obtain ⟨label, reached⟩ := step
      obtain ⟨clean, next⟩ := collectorStep_safe table globals builder safe h
      simp only [List.all_append, Bool.and_eq_true]
      exact ⟨clean, ih reached next⟩

private theorem collectorIntegerMessage_keeps {layout : Core.Closure.Layout} (globals : GlobalLookup)
    (message : Operand layout) (msgOK : collectorOperand message = true)
    (tests : List (Operand layout)) (testsOK : tests.all collectorOperand = true)
    (input : Core.Closure.Call.Environment layout) :
    resultHeap (Core.Closure.Try.integerMessageStep (tryOperations globals).eval
      (tryOperations globals).heap message input tests) = input := by
  have preserve (value : Operand layout) (ok : collectorOperand value = true) :
      resultHeap ((tryOperations globals).eval input value) = input := by
    rcases input with ⟨heap, frame⟩
    have same := collectorOperand_heap globals frame value ok heap
    unfold tryOperations
    cases h : value.prepareIn globals heap frame <;> simp [h, resultHeap] at same ⊢ <;> exact same
  induction tests generalizing input with
  | nil => rfl
  | cons test rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at testsOK
    obtain ⟨testOK, restOK⟩ := testsOK
    have same := preserve test testOK
    simp only [Core.Closure.Try.integerMessageStep]
    cases h : (tryOperations globals).eval input test with
    | error failure reached => simpa [h, resultHeap] using same
    | ok value reached =>
      simp [h, resultHeap] at same
      subst reached
      simp only
      split
      · exact ih restOK input preserve
      · have same := preserve message msgOK
        cases hmsg : (tryOperations globals).eval input message with
        | error failure reached => simpa [hmsg, resultHeap] using same
        | ok payload reached => cases payload <;> simpa [hmsg, resultHeap] using same

private def collectorStorage : State → Core.Closure.Heap
  | .running heap .. | .delivering heap .. | .receiving heap .. | .finished heap .. | .faulted heap .. =>
    heap.clearGlobalWrites

private theorem collectorFail_storage (heap : Core.Closure.Heap) (stack : Stack) (failure : Core.Closure.Failure) :
    collectorStorage (fail heap stack failure).2 = heap.clearGlobalWrites := by
  cases failure <;> rfl

private theorem collectorLocal_storage {layout : Core.Closure.Layout} (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (slot : Fin layout.locals) (value : Core.Closure.Value)
    (next : Body layout) (stack : Stack) :
    collectorStorage (resumeStore heap frame (.local slot) value next stack).2 = heap.clearGlobalWrites := rfl

private theorem collectorRunStep_storage {layout : Core.Closure.Layout} (table : CodeTable)
    (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout) (body : Body layout) (stack : Stack)
    (bodyOK : collectorBody body = true) {step : Transition}
    (advance : advanceWith table globals builder (.running heap frame body stack) = some step) :
    collectorStorage step.2 = heap.clearGlobalWrites := by
  have evaluate (operand : Operand layout) (ok : collectorOperand operand = true) :=
    collectorOperand_heap globals frame operand ok heap
  cases body <;> try simp [collectorBody] at bodyOK
  case ret value =>
    have same := evaluate value bodyOK
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    cases h : value.prepareIn globals heap frame <;> simp [h, resultHeap] at same ⊢
    · subst_vars; rfl
    · rw [collectorFail_storage, same]
  case store destination value next =>
    cases destination <;> simp [collectorBody] at bodyOK
    have same := evaluate value bodyOK.1
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    cases h : value.prepareIn globals heap frame <;> simp [h, resultHeap] at same ⊢
    · rw [collectorLocal_storage, same]
    · rw [collectorFail_storage, same]
  case storeGlobal name value next =>
    have same := evaluate value bodyOK.1
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    cases h : value.prepareIn globals heap frame <;> simp [h, resultHeap] at same ⊢
    · subst_vars; rfl
    · rw [collectorFail_storage, same]
  case assert value next =>
    have same := evaluate value bodyOK.1
    simp only [advanceWith, Option.some.injEq] at advance
    subst step
    cases h : value.prepareIn globals heap frame <;> simp [h, resultHeap] at same ⊢
    · subst_vars; split <;> rfl
    · rw [collectorFail_storage, same]
  case tryExcept plan next =>
    obtain ⟨protectedBody, handlers, otherwise⟩ := plan
    cases protectedBody with
    | nil => simp at bodyOK
    | cons action rest =>
      cases rest with
      | cons first more => simp at bodyOK
      | nil =>
        cases handlers with
        | cons handler handlers => cases action <;> simp at bodyOK
        | nil =>
          cases otherwise with
          | cons first rest => cases action <;> simp at bodyOK
          | nil =>
            cases action <;> simp at bodyOK
            rename_i tests message
            have testsOK : tests.all collectorOperand = true := by simpa using bodyOK.2.1
            have same := collectorIntegerMessage_keeps globals message bodyOK.2.2 tests testsOK (heap, frame)
            simp only [advanceWith, Option.some.injEq] at advance
            subst step
            unfold Core.Closure.Try.run Core.Closure.Try.runSuite Core.Closure.Try.step
            cases h : Core.Closure.Try.integerMessageStep (tryOperations globals).eval
              (tryOperations globals).heap message (heap, frame) tests <;> simp [h, resultHeap] at same ⊢
            · subst_vars; rfl
            · rename_i error reached
              subst reached
              cases error <;> rfl

private theorem collectorStep_storage (table : CodeTable) (globals : GlobalLookup)
    (builder : Core.Closure.Class.Builder) {state : State} (safe : collectorRestSafe state) {step : Transition}
    (advance : advanceWith table globals builder state = some step) :
    collectorStorage step.2 = collectorStorage state := by
  cases state with
  | running heap frame body stack => exact collectorRunStep_storage table globals builder heap frame body stack safe.1 advance
  | delivering heap stack result =>
    cases stack <;> simp only [advanceWith, Core.Closure.Call.finish, Option.some.injEq] at advance <;> subst step <;> rfl
  | receiving heap caller stack result =>
    obtain ⟨callerOK, _⟩ := safe
    cases h : caller.continuation with
    | none => simp [storeReturnSafe, h] at callerOK
    | some pair =>
      rcases pair with ⟨destination, next⟩
      unfold storeReturnSafe at callerOK
      rw [h] at callerOK
      cases destination <;> try contradiction
      rename_i destination
      cases destination <;> try contradiction
      cases result <;> simp only [advanceWith, receive, h, Option.some.injEq] at advance <;> subst step <;> rfl
  | finished | faulted => simp [advanceWith] at advance

private theorem collectorPrefix_storage (table : CodeTable) (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    (fuel : Nat) (state : State) (safe : collectorRestSafe state) :
    collectorStorage (runPrefixWith table globals builder fuel state).2 = collectorStorage state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    rw [runPrefixWith]
    cases h : advanceWith table globals builder state with
    | none => rfl
    | some step =>
      obtain ⟨label, reached⟩ := step
      exact (ih reached (collectorStep_safe table globals builder safe h).2).trans
        (collectorStep_storage table globals builder safe h)

/-- A reached admitted collector frame can only return to the synthetic
result store; no additional entry event can occur in that remainder. -/
private theorem collectorRest_noEntry {layout : Core.Closure.Layout} (table : CodeTable) (globals : GlobalLookup)
    (builder : Core.Closure.Class.Builder) (fuel : Nat) (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (body : Body layout) (allowed : collectorBody body = true) :
    let callerFrame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let slot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let caller : Core.Closure.Call.Saved Continuation := ⟨_, callerFrame, some (.store slot, .ret (.read slot))⟩
    (runPrefixWith table globals builder fuel (.running heap frame body [caller])).1.all
      (fun | .enter _ => false | _ => true) = true :=
  collectorSafePrefix table globals builder fuel _ ⟨allowed, rfl⟩

private theorem runPrefix_fromOne (table : CodeTable) (globals : GlobalLookup) (builder : Core.Closure.Class.Builder)
    (state : State) (fuel : Nat) :
    let one := runPrefixWith table globals builder 1 state
    (runPrefixWith table globals builder (fuel + 1) state).1 =
      one.1 ++ (runPrefixWith table globals builder fuel one.2).1 := by
  cases h : advanceWith table globals builder state with
  | none => cases fuel <;> simp [runPrefixWith, h]
  | some step => rcases step with ⟨label, reached⟩; simp [runPrefixWith, h]

/-- At positive fuel a checked binder enters once, and the admitted body and
its return continuation cannot add any other entry event. -/
theorem directCollectorTrace_once (space : Namespace) (context : CallContext) (closure : Function)
    (actuals : List Int) (definition : Core.Closure.Dispatch.Definition Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout) (fuel : Nat)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (bound : Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int)
      context.heap = .ok environment) (allowed : collectorBody definition.body = true) :
    let invocation := (callbackSession space context.heap).prepareCall .discard (.literal (.function closure))
      (positionalIntOperands actuals)
    ∃ tail, (invocation.runPrefix context.table (fuel + 1)).1 = .enter (.function closure) :: tail ∧
      tail.all (fun | .enter _ => false | _ => true) = true := by
  let invocation := (callbackSession space context.heap).prepareCall .discard (.literal (.function closure))
    (positionalIntOperands actuals)
  change ∃ tail, (runPrefixWith context.table invocation.globals invocation.classBuilder (fuel + 1) invocation.state).1 =
    .enter (.function closure) :: tail ∧ tail.all (fun | .enter _ => false | _ => true) = true
  have one := directCollector_enter (callbackSession space context.heap) context.table closure actuals definition environment
    resolved bound
  change runPrefixWith context.table invocation.globals invocation.classBuilder 1 invocation.state = _ at one
  rw [runPrefix_fromOne, one]
  exact ⟨_, rfl, collectorRest_noEntry context.table invocation.globals invocation.classBuilder fuel
    environment.1 environment.2 definition.body allowed⟩

private theorem packed_lookup (heap : Core.Closure.Heap) (actuals : List Int) (identity : Core.Closure.CellId)
    (live : identity.address < heap.next) :
    (Core.Closure.Dispatch.packPositionals heap (.flat (actuals.map Core.Module.TupleDispatch.Element.int))).2.lookup identity =
      heap.lookup identity := by
  cases actuals with
  | nil => rfl
  | cons head tail => exact Core.Closure.Heap.lookup_allocate_old heap _ identity live

/-- The temporary argument tuple uses a fresh cell. The entered checked body
and its synthetic caller can change only global writes, not old storage. -/
theorem directCollector_keepsFrameBuiltins (session : Core.Module.Functions.Session) (table : CodeTable)
    (closure : Function) (actuals : List Int) (bound : actuals.length ≤ 3)
    (definition : Core.Closure.Dispatch.Definition Body closure.code.layout)
    (environment : Core.Closure.Call.Environment closure.code.layout)
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (boundEnvironment : Core.Closure.Dispatch.bindDefinition closure definition (actuals.map Core.Closure.Value.int)
      session.heap = .ok environment) (allowed : collectorBody definition.body = true)
    (collector : definition.collectPositionals = true) (captures : closure.code.layout.captures = 0)
    (slot : Fin closure.code.layout.locals) (slots : definition.parameters.slots = [.local slot]) (fuel : Nat)
    (classify : Core.Closure.Heap → Core.Closure.RuntimeError → Failure) (object : Core.Module.Dictionary.Object)
    (live : object.address < session.heap.next) :
    let invocation := session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)
    let reached := (invocation.runPrefix table fuel).2.state
    (observeDirectCallWith classify reached).2.namespaceDictionaryEntries? object =
      session.heap.namespaceDictionaryEntries? object := by
  let invocation := session.prepareCall .discard (.literal (.function closure)) (positionalIntOperands actuals)
  change (observeDirectCallWith classify (runPrefixWith table invocation.globals invocation.classBuilder fuel
    invocation.state).2).2.namespaceDictionaryEntries? object = _
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have one := directCollector_enter session table closure actuals definition environment resolved boundEnvironment
    change runPrefixWith table invocation.globals invocation.classBuilder 1 invocation.state = _ at one
    have continuation : (runPrefixWith table invocation.globals invocation.classBuilder (fuel + 1) invocation.state).2 =
        (runPrefixWith table invocation.globals invocation.classBuilder fuel
          (runPrefixWith table invocation.globals invocation.classBuilder 1 invocation.state).2).2 := by
      cases h : advanceWith table invocation.globals invocation.classBuilder invocation.state with
      | none => cases fuel <;> simp [runPrefixWith, h]
      | some step => rcases step with ⟨label, reached⟩; simp [runPrefixWith, h]
    rw [continuation, one]
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let localSlot : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let caller : Core.Closure.Call.Saved Continuation := ⟨_, frame, some (.store localSlot, .ret (.read localSlot))⟩
    let entered := State.running environment.1 environment.2 definition.body [caller]
    have stable := collectorPrefix_storage table invocation.globals invocation.classBuilder fuel entered ⟨allowed, rfl⟩
    have env := directCollector_bindInts closure definition session.heap actuals bound slot slots collector captures
    rw [boundEnvironment] at env
    have start := congrArg (fun (out : Except Core.Closure.Failure (Core.Closure.Heap × Option Core.Closure.Value)) =>
      out.toOption.map Prod.fst) env
    simp only [Except.map, Except.toOption, Option.map_some, Option.some.injEq] at start
    have old : environment.1.lookup ⟨object.address⟩ = session.heap.lookup ⟨object.address⟩ := by
      rw [start, Core.Closure.Function.freshFrame, Core.Closure.Frame.fresh,
        Core.Closure.Heap.lookup_reserve_old]
      · exact packed_lookup session.heap actuals _ live
      · cases actuals with
        | nil => exact live
        | cons head tail =>
          change object.address < session.heap.next + 1
          omega
    change (observeDirectCallWith classify (runPrefixWith table invocation.globals invocation.classBuilder fuel
      entered).2).2.namespaceDictionaryEntries? object = _
    generalize (runPrefixWith table invocation.globals invocation.classBuilder fuel entered).2 = reached at stable ⊢
    have sameLookup (a b : Core.Closure.Heap) (same : a.clearGlobalWrites = b.clearGlobalWrites) :
        a.lookup ⟨object.address⟩ = b.lookup ⟨object.address⟩ := by
      change a.clearGlobalWrites.lookup ⟨object.address⟩ = b.clearGlobalWrites.lookup ⟨object.address⟩
      rw [same]
    cases reached <;> simp only [observeDirectCallWith, collectorStorage] at stable ⊢ <;>
      rw [Core.Closure.Heap.namespaceDictionaryEntries?, sameLookup _ _ stable, old] <;> rfl

end CollectorTrace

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
      prepareSeededStarredList space context callee spread = .ok prepared := by
  have heap_eq : (callbackSession space context.heap).heap = context.heap := rfl
  constructor
  · simp [prepareStarredListAssertion, prepareStarredCall, heap_eq, target, argument, live]
  · simp [prepareSeededStarredList, readStarredName, target, argument, bind, Except.bind, live, allowed,
      pure, Except.pure]

/-- The Seeded observer consumes the exact return used by Ordinary's
`.returnedNone` stage, not the receipt's rendered value. -/
theorem observeStarredListIn_returned (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Core.Closure.Heap} {value : Core.Closure.Value}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (returned : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.ok value)) :
    observeStarredListIn space context callee spread =
      (⟨if isStarredListNone value then .ok none else .error (.raised (.assertionError .empty)),
        [⟨callee, ⟨.ok (seededValue value), none⟩⟩], none⟩, heap) := by
  simp [observeStarredListIn, prepared, returned, settleStarredListIn, reachedArgument,
    reachedArgumentWith, observeDirectCallWith, argumentObservation, Except.bind, Except.map, Except.mapError]

theorem observeStarredListIn_raised (space : Namespace) (context : CallContext)
    {callee spread : String} {invocation : Core.Module.Functions.Invocation}
    {heap : Core.Closure.Heap} {error : Core.Closure.RuntimeError}
    (prepared : prepareSeededStarredList space context callee spread = .ok invocation)
    (raised : (invocation.runPrefix context.table context.fuel).2.state = .finished heap (.error error)) :
    let failure := callbackError (applyGlobalWrites space heap) error
    observeStarredListIn space context callee spread =
      (⟨.error (.ofCall failure), [⟨callee, ⟨.error failure, none⟩⟩], none⟩, heap) := by
  simp [observeStarredListIn, prepared, raised, settleStarredListIn, reachedArgument,
    reachedArgumentWith, observeDirectCallWith, argumentObservation, Except.bind, Except.map, Except.mapError]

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
      protectedStarredFailure space context callee (.inr argument) = .raised (.runtime error) := by
  have heap_eq : (callbackSession space context.heap).heap = context.heap := rfl
  constructor
  · cases argument <;> simp [prepareProtectedStarredDiscard, prepareStarredCall, heap_eq, target, embed,
      protectedStarredNonList, protectedStarredNonListWith, Core.Closure.Value.scalar?, resolved]
  · cases argument <;> simp [protectedStarredFailure, readStarredName, target, embed, recorded,
      protectedStarredNonListWith, Core.Closure.Value.scalar?, resolved, eligible]

theorem matchHandler_runtimeStock_project (space : Namespace) (heap : Core.Closure.Heap)
    (error : Core.Closure.RuntimeError) (filter : String) (kind : Option Core.Closure.ExceptionClass)
    (visible : space.lookupGlobal filter = kind.map Core.Module.SeededCall.Value.exceptionClass) :
    ((Compile.ModuleEntry.Functions.Run.matchHandler (callbackSession space heap) (.raised error) filter).mapError
      (fun | .raised raised => ModuleFailure.raised (.runtime raised) | _ => .unsupported)) =
        matchHandler space (.raised (.runtime error)) filter := by
  cases kind <;> simp [Compile.ModuleEntry.Functions.Run.matchHandler, matchHandler, callbackSession,
    visible, ordinaryValue?, handlerClass, Core.Closure.Exception.handlerClass,
    Compile.ModuleEntry.Functions.ExceptionalTry.matchClass, Core.Closure.Exception.matchClass,
    Core.Closure.Exception.HandlerClass.checked, Core.Module.SeededCall.Raised.classify, Except.map, Except.mapError]
  rfl

/-- The exact selected descriptor and integer use the same pure binding
failure (or structural fault) on the projected reached heap. -/
theorem protectedKeywordFailure_project (space : Namespace) (context : CallContext)
    {callee : String} (keyword : String) {input : Sum String Int} {closure : Function} {value : Int}
    (target : context.heap.lookupGlobal (callbackSession space context.heap).globals callee = some (.function closure))
    (actual : input.elim (context.heap.lookupGlobal (callbackSession space context.heap).globals)
      (some ∘ Core.Closure.Value.int) = some (.int value))
    (recorded : closure ∈ context.published) :
    protectedKeywordFailure space context callee keyword input =
      keywordPreparationFailure (Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard
        context.table (callbackSession space context.heap) callee keyword input) := by
  have projectedTarget : (callbackSession space context.heap).heap.lookupGlobal
      (callbackSession space context.heap).globals callee = some (.function closure) := target
  cases input with
  | inl name =>
    change context.heap.lookupGlobal (callbackSession space context.heap).globals name = some (.int value) at actual
    have projectedActual : (callbackSession space context.heap).heap.lookupGlobal
        (callbackSession space context.heap).globals name = some (.int value) := actual
    simp [protectedKeywordFailure, readStarredName, Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard,
      Compile.ModuleEntry.Functions.Run.prepareKeywordInputs, target, actual, projectedTarget, projectedActual, recorded]
    rfl
  | inr literal =>
    simp [protectedKeywordFailure, readStarredName, Compile.ModuleEntry.Functions.Run.prepareProtectedKeywordDiscard,
      Compile.ModuleEntry.Functions.Run.prepareKeywordInputs, target, projectedTarget, recorded]
    rfl

theorem protectedArityFailure_withinProfile_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {actuals : List Core.Closure.Value} {heap : Core.Closure.Heap}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (checked : protectedArityOperands arguments = true)
    (prepared : prepareProtectedArityInputs (callbackSession space context.heap) name arguments =
      .ok (.function closure, actuals) heap)
    (recorded : closure ∈ context.published) (integers : actuals.all exactArityActual = true)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (noMapping : definition.keywordCollector = none)
    (profile : 0 < definition.parameters.slots.length ∨ actuals.length = 1)
    (bounded : definition.parameters.slots.length ≤ 3)
    (mismatch : actuals.length ≠ definition.parameters.slots.length)
    (live : Core.Closure.Call.firstDangling closure heap = none) :
    let error := Core.Closure.RuntimeError.positionalArity definition.parameters.slots.length actuals.length
    let ordinary := ((callbackSession space context.heap).prepareCall .discard (.readGlobal name) arguments).runPrefix
      context.table 2
    prepareProtectedArityFailure? space context name arguments = some (.raised (.runtime error), heap) ∧
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) := by
  have binding : Core.Closure.Dispatch.bindDefinition closure definition actuals heap =
      .error (.defined (.positionalArity definition.parameters.slots.length actuals.length)) := by
    simp [Core.Closure.Dispatch.bindDefinition, Core.Closure.Dispatch.prepareInputs, Core.Closure.Call.bindPositional,
      live, fixed, noDefaults, noMapping, mismatch]
  constructor
  · simp [prepareProtectedArityFailure?, checked, prepared, recorded, integers, protectedArityFailure,
      resolved, protectedStarredSignature, fixed, noDefaults, noMapping, profile, bounded, mismatch, binding]
  · have evaluated : Core.Closure.Executor.evalCallIn (callbackSession space context.heap).globals
        (callbackSession space context.heap).heap (⟨fun _ => none, Fin.elim0, Fin.elim0⟩ : Core.Closure.Frame ⟨1, 0, 0⟩)
        (Core.Module.Functions.Operand.readGlobal name).lower (arguments.map (·.lower)) =
          .ok (.function closure, actuals) heap := prepared
    simp [Core.Module.Functions.Session.prepareCall, Core.Module.Functions.Invocation.runPrefix,
      Core.Closure.Executor.runPrefixWith, Core.Closure.Executor.advanceWith, Core.Closure.Executor.invoke,
      evaluated, Core.Closure.Value.nativeCallable?, Core.Closure.Dispatch.dispatch,
      resolved, binding, Core.Closure.Executor.failDispatch, Core.Closure.Executor.fail, Core.Closure.Call.finish]

theorem protectedNullaryArityFailure_project (space : Namespace) (context : CallContext)
    {name : String} {arguments : List Core.Module.Functions.Operand} {closure : Function}
    {argument : Int} {heap : Core.Closure.Heap}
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
      (ordinary.1, ordinary.2.state) = ([.complete (.error error)], .finished heap (.error error)) := by
  simpa [nullary] using protectedArityFailure_withinProfile_project space context checked prepared recorded
    (by simp [exactArityActual]) resolved fixed noDefaults noMapping (Or.inr rfl)
    (by simp [nullary]) (by simp [nullary]) live

theorem observeNestedCallIn_instance {space : Namespace} {context : CallContext}
    {outer inner className : String} {operand : Core.Module.Functions.Operand}
    {value : Value} {kind : Core.Module.SeededCall.Builtin} {result : Bool}
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (evaluated : (lowerCallOperand operand).eval space #v[] = .ok value)
    (classBinding : space.lookupGlobal className = some (.builtin kind))
    (tested : Core.Module.SeededCall.invoke (.builtin .isinstance) [value, .builtin kind] =
      .ok (.bool result)) :
    observeNestedCallIn space context .discard outer
      [.call inner [operand, .readGlobal className]] =
      (⟨if result then .ok none else .error (.raised (.assertionError (.boolean false))),
        [⟨inner, ⟨.ok (.bool result), none⟩⟩,
         ⟨outer, ⟨if result then .ok .none else .error (.raised (.assertionError (.boolean false))), none⟩⟩], none⟩,
        context.heap) := by
  have resolved : Core.Module.SeededCall.resolveCall space #v[] (.global inner)
      [lowerCallOperand operand, lowerCallOperand (.readGlobal className)] =
      .ok (.builtin .isinstance, [value, .builtin kind]) := by
    have readClass : (lowerCallOperand (.readGlobal className)).eval space #v[] =
        .ok (.builtin kind) := by
      simp [lowerCallOperand, Core.Module.SeededCall.Operand.eval, classBinding]
    have readProbe : (Core.Module.SeededCall.Operand.global inner).eval space #v[] =
        .ok (.builtin .isinstance) := by
      simp [Core.Module.SeededCall.Operand.eval, probe]
    simp only [Core.Module.SeededCall.resolveCall, Core.Module.SeededCall.Operand.evalList,
      evaluated, readClass, readProbe, Except.bind, Except.map]
  have testedObservation : Core.Module.SeededCall.invokeObserved (.builtin .isinstance)
      [value, .builtin kind] = ⟨.ok (.bool result), none⟩ := by
    cases value <;> cases kind <;>
      exact congrArg (fun outcome => Core.Module.SeededCall.CallObservation.mk outcome none) tested
  have assertionObservation : Core.Module.SeededCall.invokeObserved (.helper .assertTrue) [.bool result] =
      ⟨if result then .ok .none else .error (.raised (.assertionError (.boolean false))), none⟩ := by
    change Core.Module.SeededCall.CallObservation.mk
      (Core.Module.SeededCall.invoke (.helper .assertTrue) [.bool result]) none = _
    cases result <;> simp [Core.Module.SeededCall.invoke_assertTrue_true,
      Core.Module.SeededCall.invoke_assertTrue_false]
  cases result <;>
    simp [observeNestedCallIn, observeRemainingCallIn, observeArgumentsIn, observeArgumentIn, observeNamedArgument,
      generatorArgument, argumentObservation,
      resolved, helper, invokeArgumentIn, invokeNestedTarget, invokeDescriptor, acceptObservation,
      acceptCall, testedObservation, assertionObservation, Except.bind, Except.map, Except.mapError,
      ModuleFailure.ofCall]

theorem observeNestedCallIn_intInstance {space : Namespace} {context : CallContext}
    {outer inner className : String} (value : Int)
    (helper : space.lookupGlobal outer = some (.helper .assertTrue))
    (probe : space.lookupGlobal inner = some (.builtin .isinstance))
    (classBinding : space.lookupGlobal className = some (.builtin .int)) :
    observeNestedCallIn space context .discard outer
      [.call inner [.literal (.int value), .readGlobal className]] =
      (⟨.ok none, [⟨inner, ⟨.ok (.bool true), none⟩⟩, ⟨outer, ⟨.ok .none, none⟩⟩], none⟩, context.heap) :=
  observeNestedCallIn_instance helper probe rfl classBinding
    (Core.Module.SeededCall.invoke_isinstance_int_int value)

theorem observeNestedCallIn_innerPreparationError {space : Namespace} {context : CallContext}
    {outer inner : String} {operands : List Core.Module.Functions.Operand} {callee : Value} {error : Failure}
    (outerFound : space.lookupGlobal outer = some callee)
    (ambient : context.frameBuiltins = none)
    (failed : Core.Module.SeededCall.resolveCall space #v[] (.global inner) (operands.map lowerCallOperand) =
      .error error) :
    observeNestedCallIn space context .discard outer [.call inner operands] =
      (⟨.error (.ofCall error), [⟨inner, ⟨.error error, none⟩⟩], none⟩, context.heap) := by
  simp [observeNestedCallIn, observeRemainingCallIn, observeArgumentsIn, observeArgumentIn, observeNamedArgument,
    argumentObservation,
    outerFound, ambient, failed, Except.mapError]

theorem evalDictionaryGet_agrees (space : Namespace) (heap : Core.Closure.Heap)
    (globals : Core.Closure.Executor.GlobalLookup) (test : Core.Module.Dictionary.Get)
    (same : (fun name => (space.lookupGlobal name).map Value.dictionaryRead) =
      fun name => (globals name).map Core.Closure.Value.dictionaryRead) :
    evalDictionaryGet space heap test =
      ((Core.Closure.evalDictionaryGet heap globals test).map seededValue).mapError (fun
        | .defined error => .raised (.runtime error)
        | _ => .unsupported) := by
  unfold evalDictionaryGet Core.Closure.evalDictionaryGet
  rw [same]
  cases test.eval (fun name => (globals name).map Core.Closure.Value.dictionaryRead) heap.dictionaryEntries? with
  | error error => cases error <;> rfl
  | ok value =>
    cases value with
    | text _ => rfl
    | intTuple address values => cases address <;> rfl
    | scalar value => cases value <;> rfl

theorem intDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Closure.IntDivModOp) (numerator divisor : Int) :
    (lowerCallOperand (.intDivMod op numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intDivMod op numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases op.eval numerator divisor <;> rfl

theorem intTrueDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (numerator divisor : Int) :
    (lowerCallOperand (.intTrueDiv numerator divisor)).eval space #v[] =
      (((Core.Module.Functions.Operand.intTrueDiv numerator divisor).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases Core.Closure.trueDivideInt numerator divisor <;> rfl

theorem floatDivMod_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (op : Core.Binary64.FloatDivModOp) (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDivMod op operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDivMod op operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith, Core.Module.SeededCall.floatDivisionResult]
  cases Core.Closure.floatDivMod op operands <;> rfl

theorem floatDiv_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatDiv operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatDiv operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith]
  cases Core.Closure.trueDivideFloat operands <;> rfl

private theorem floatArithmeticResult_agrees
    (result : Except Core.Binary64.FloatArithmeticError Silmaril.Numeric.Ieee754.F64.Finite) :
    Core.Module.SeededCall.floatArithmeticResult result =
      ((Core.Closure.floatArithmeticResult result).map seededValue).mapError (fun
        | .defined error => .raised (.runtime error)
        | _ => .unsupported) := by
  cases result with
  | ok _ => rfl
  | error error => cases error <;> rfl

private theorem reachedValue (heap : Core.Closure.Heap) (result : Except Core.Closure.Failure Core.Closure.Value) :
    Core.Closure.Executor.preparationResult (Core.Closure.Executor.withHeap heap result) = result := by
  cases result <;> rfl

theorem mixedAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (integer : Int) (floating : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.mixedAdd integer floating)).eval space #v[] =
      (((Core.Module.Functions.Operand.mixedAdd integer floating).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.mixedAdd]
  exact floatArithmeticResult_agrees (Core.Binary64.mixedAdd integer floating)

theorem floatAdd_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (left right : Silmaril.Numeric.Ieee754.F64.Finite) :
    (lowerCallOperand (.floatAdd left right)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatAdd left right).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [lowerCallOperand, Core.Module.SeededCall.Operand.eval, Core.Module.Functions.Operand.lower,
    Core.Closure.Executor.Operand.evalIn, Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith, Core.Closure.floatAdd]
  cases Core.Binary64.addFinite? left right <;> rfl

theorem floatSub_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatSub operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatSub operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.floatSub]
  exact floatArithmeticResult_agrees (Core.Binary64.subtract operands)

theorem floatMul_operand_agrees {layout : Core.Closure.Layout} (space : Namespace)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap) (frame : Core.Closure.Frame layout)
    (operands : Core.Binary64.FloatOperands) :
    (lowerCallOperand (.floatMul operands)).eval space #v[] =
      (((Core.Module.Functions.Operand.floatMul operands).lower.evalIn globals heap frame).map
        seededValue).mapError (fun
          | .defined error => .raised (.runtime error)
          | _ => .unsupported) := by
  simp only [Core.Module.Functions.Operand.lower, Core.Closure.Executor.Operand.evalIn,
    Core.Closure.Executor.Operand.prepareIn, Core.Closure.Executor.Operand.evalWith, reachedValue, lowerCallOperand,
    Core.Module.SeededCall.Operand.eval, Core.Closure.floatMul]
  exact floatArithmeticResult_agrees (Core.Binary64.multiply operands)

theorem observeArguments_iff {space : Namespace} {arguments : List Argument}
    {values : Except Failure (List Value)} {calls : List CallEvent} :
    observeArguments space arguments = (values, calls) ↔ EvaluatesArguments space arguments values calls := by
  constructor
  · induction arguments generalizing values calls with
    | nil =>
      intro observed
      cases observed
      exact .nil
    | cons argument rest ih =>
      intro observed
      cases first : observeArgument space argument with
      | mk result firstCalls =>
        cases result with
        | error error =>
          rw [observeArguments, first] at observed
          cases observed
          exact .stop first
        | ok value =>
          cases tail : observeArguments space rest with
          | mk tailValues tailCalls =>
            rw [observeArguments, first, tail] at observed
            cases observed
            exact .next first (ih tail)
  · intro evaluated
    induction evaluated with
    | nil => rfl
    | stop failed => simp [observeArguments, failed]
    | next first _ ih => simp [observeArguments, first, ih]

theorem preserves_builtins {scope : Languages.Python.Source.Scope} (space : Namespace)
    (instructions : List (Instruction scope)) (context : CallContext) (lists : Core.Module.ListHeap)
    (adjacent : Option AdjacentPublication := none) :
    (runInstructionsIn space context instructions lists adjacent).residual.builtins = space.builtins := by
  induction instructions generalizing space context lists adjacent with
  | nil => rfl
  | cons instruction rest ih =>
    cases instruction <;> simp only [runInstructionsIn]
    case tryCalls plan =>
      split <;> simp [ih, TryReached.namespaceIn]
    all_goals
      split
      · simp [Effect.reachedNamespace]
        split <;> rfl
      · rw [ih]
        rename_i binding _
        cases binding with
        | none =>
          simp [Effect.reachedNamespace]
          split <;> rfl
        | some pair =>
          obtain ⟨name, value⟩ := pair
          simp [Effect.reachedNamespace, Namespace.bind_preserves_builtins]
          split <;> rfl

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
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  have recorded : closure ∈ context.published := by
    by_contra absent
    simp [CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, absent] at admitted
  simp [runInstructionsIn, effectWithLists, effect, observeModuleFlatCallIn, nonTuple, capturedFlatOperands?,
    capturedIntegerEquality?, observeFlatCallIn, Core.Module.SeededCall.resolveCall,
    Core.Module.SeededCall.Operand.eval, found, Core.Module.SeededCall.Operand.evalList,
    Except.bind, Except.map, invokeSavedDiscard?, recorded, invokeFlatCall, admitted]
  generalize (nullaryInvocation space context closure |>.runPrefix context.table context.fuel).2.state =
    state
  cases state with
  | finished heap result => cases result <;> rfl
  | _ => rfl

theorem run_directDiscard_unsupported {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name : String} {closure : Function} {rest : List (Instruction scope)}
    (found : space.lookupGlobal name = some (.function closure))
    (rejected : context.acceptsPublishedCall closure = false)
    (notSaved : closure ∉ context.savedPublished) (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call .discard name [] :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  simp [runInstructionsIn, effectWithLists, effect, finishGlobalWrites, applyGlobalWrites, observeModuleFlatCallIn, nonTuple,
    capturedFlatOperands?, capturedIntegerEquality?, observeFlatCallIn, Core.Module.SeededCall.resolveCall,
    Core.Module.SeededCall.Operand.eval, found, Core.Module.SeededCall.Operand.evalList,
    Except.bind, Except.map, Except.mapError, invokeSavedDiscard?, notSaved, invokeFlatCall, rejected,
    acceptObservation, ModuleFailure.ofCall]

theorem savedHelperSingleDefault {layout : Core.Closure.Layout} {parameters : Core.Closure.Parameters layout}
    (defaults : Core.Closure.Call.PositionalDefaults parameters) (arity : parameters.slots.length = 1)
    (saved : Int) (values : defaults.values = [.int saved]) (override : Option Int) :
    defaults.complete (override.toList.map Core.Closure.Value.int) = .ok [.int (override.getD saved)] := by
  cases override with
  | none =>
    apply Core.Closure.Call.PositionalDefaults.complete_iff.mpr
    simp [Core.Closure.Call.PositionalDefaults.required, arity, values]
  | some actual =>
    exact Core.Closure.Call.PositionalDefaults.complete_full (by simp [arity])

theorem prepareSavedPositionals_ints {context : CallContext} {closure : Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (integers : List Int) (bounded : integers.length ≤ 9)
    (recorded : closure ∈ context.savedPublished) (notFixed : closure ∉ context.published)
    (resolved : Core.Closure.Dispatch.resolve context.table closure.code = .ok definition)
    (checked : savedDiscardProfile definition = true) :
    prepareSavedPositionals? context closure (integers.map .int) = some (positionalIntOperands integers) := by
  have mapped (xs : List Int) : (xs.map Value.int).mapM factoryOperand = some (positionalIntOperands xs) := by
    induction xs with
    | nil => rfl
    | cons n rest ih =>
      simp only [List.map_cons, List.mapM_cons, factoryOperand, ih, positionalIntOperands]
      rfl
  simp [prepareSavedPositionals?, recorded, notFixed, resolved, checked, bounded, mapped]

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
        | (.error error, heap) => (⟨.error error, [], none⟩, heap)) := by
  have prepared := prepareSavedPositionals_ints integers bounded recorded notFixed resolved checked
  simp [effect, observeModuleFlatCallIn, nonTuple, ambient, observeFlatCallIn, selected, invokeSavedDiscard?,
    recorded, notFixed, prepared, positionalIntOperands]
  obtain ⟨result, heap⟩ := observeDirectCall space
    (ordinaryCall space context closure (integers.map fun value => .literal (.int value)))
  cases result <;> rfl

theorem factoryOperands_iff {values : List Value} {operands : List Core.Module.Functions.Operand} :
    factoryOperands values = some operands ↔
      ∃ integers : List Int, integers.length ≤ 3 ∧ values = integers.map .int ∧
        operands = integers.map (fun value => .literal (.int value)) := by
  have mapped (values : List Value) (operands : List Core.Module.Functions.Operand) :
      values.mapM factoryOperand = some operands ↔
        ∃ integers : List Int, values = integers.map .int ∧
          operands = integers.map (fun value => .literal (.int value)) := by
    induction values generalizing operands with
    | nil =>
      constructor
      · intro equal
        exact ⟨[], rfl, by simpa using equal.symm⟩
      · rintro ⟨integers, empty, rfl⟩
        cases integers <;> simp_all
    | cons value values ih =>
      constructor
      · intro equal
        cases value with
        | int value =>
          cases tail : values.mapM factoryOperand with
          | none => simp [factoryOperand, tail] at equal
          | some tailOperands =>
            obtain ⟨integers, source, target⟩ := (ih tailOperands).mp tail
            exact ⟨value :: integers, by simp [source], by
              simpa [factoryOperand, tail, target] using equal.symm⟩
        | _ => simp [factoryOperand] at equal
      · rintro ⟨integers, source, rfl⟩
        cases integers with
        | nil => simp at source
        | cons first rest =>
          simp only [List.map_cons, List.cons.injEq] at source
          obtain ⟨rfl, remaining⟩ := source
          have tail := (ih _).mpr ⟨rest, remaining, rfl⟩
          simp [factoryOperand, tail]
  constructor
  · intro accepted
    by_cases length : values.length ≤ 3
    · simp only [factoryOperands, length, ite_true, mapped] at accepted
      obtain ⟨integers, source, target⟩ := accepted
      exact ⟨integers, by simpa [source] using length, source, target⟩
    · simp [factoryOperands, length] at accepted
  · rintro ⟨integers, length, rfl, rfl⟩
    have size : (integers.map Value.int).length ≤ 3 := by simpa using length
    simp only [factoryOperands, size, ite_true, mapped]
    exact ⟨integers, rfl, rfl⟩

theorem run_factory_unrecorded {scope : Source.Scope} {space : Namespace} {context : CallContext}
    {name target : String} {closure : Function} {arguments : List Core.Module.Functions.Operand}
    {values : List Value} {rest : List (Instruction scope)}
    (resolved : Core.Module.SeededCall.resolveCall space #v[] (.global name)
      (arguments.map lowerCallOperand) = .ok (.function closure, values))
    (unpublished : closure ∉ context.published) (unescaped : closure ∉ context.escaped)
    (nonTuple : capturedTupleFlat context name = false) :
    runInstructionsIn space context (.call (.bindGlobal target) name arguments :: rest) =
      ⟨applyGlobalWrites space context.heap, .error .unsupported, [⟨name, ⟨.error .unsupported, none⟩⟩], context.heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  have denied (arity : Nat) : context.acceptsFactory closure arity = false := by
    simp [CallContext.acceptsFactory, CallContext.acceptsCallFrom, unpublished, unescaped]
  have deniedTuple (arity : Nat) : context.acceptsTupleResult closure arity = false := by
    simp [CallContext.acceptsTupleResult, CallContext.acceptsPublishedCall, CallContext.acceptsCallFrom, unpublished]
  have deniedClass : context.classFactoryOrigin closure = .other := by
    simp [CallContext.classFactoryOrigin, unpublished]
  cases operands : factoryOperands values <;>
    simp [runInstructionsIn, effectWithLists, effect, finishGlobalWrites, applyGlobalWrites, observeModuleFlatCallIn, nonTuple,
      capturedFlatOperands?, observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, operands, denied, deniedTuple, deniedClass,
      invokePublishedFloat, unpublished, acceptObservation, ModuleFailure.ofCall, Except.bind, Except.mapError]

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
        ⟨applyGlobalWrites space heap, .error .directCallFuelExhausted, [], heap.clearGlobalWrites, Core.Module.ListHeap.empty⟩ := by
  simp only [runInstructionsIn, effectWithLists, effect, observeModuleFlatCallIn, nonTuple, Bool.false_eq_true, ite_false, capturedFlatOperands?,
    observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, profile, admitted, ite_true]
  generalize ordinaryCall space context closure operands = state
  cases state with
  | finished heap result =>
    cases result with
    | ok value => cases value <;> rfl
    | error error => rfl
  | _ => rfl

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
      { tail with calls := ⟨name, ⟨.ok (.linkedClass definition), none⟩⟩ :: tail.calls } := by
  simp only [runInstructionsIn, effectWithLists, effect, observeModuleFlatCallIn, nonTuple, capturedFlatOperands?,
    observeFlatCallIn, resolved, invokeSavedDiscard?, invokeFlatCall, profile, noClosure,
    noTuple, Bool.false_eq_true, ite_false, origin, finished, observeClassFactory, live, ite_true]
  rfl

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
  by
    simp [runInstructionsIn, effectWithLists, effect, invokeAdjacentKeywordDiscard, found, admitted]
    generalize (((callbackSession space context.heap).prepareCall .discard
      (.literal (.function closure)) [.literal (.int value)]).runPrefix context.table context.fuel).2.state =
      state
    cases state with
    | finished heap result => cases result <;> rfl
    | _ => rfl

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Seeded
