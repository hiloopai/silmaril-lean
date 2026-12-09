module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.DecoratedDefinition.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NullaryIntegerActual.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ListDisplay.Thms
public import Silmaril.Languages.Python.Core.Module.Functions.Thms
public import Silmaril.Languages.Python.Core.Module.TupleDispatch.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleIdentity.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TextSlice.Thms
public import Silmaril.Languages.Python.Core.Closure.Finite.Executor.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedTupleEquality.Execution.Thms
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.Prefix

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run

theorem prepareLivePair_calleeError {session : Core.Module.Functions.Session}
    {destination : Core.Module.Functions.Destination} {name left right : String} {failure : Core.Closure.Failure}
    (missing : session.readLiveName name = .error failure) :
    prepareLivePair session destination name left right = .error failure := by
  simp [prepareLivePair, prepareLiveCall, missing, bind, Except.bind]

theorem prepareLivePair_leftError {session : Core.Module.Functions.Session}
    {destination : Core.Module.Functions.Destination} {name left right : String}
    {callee : Core.Closure.Value} {failure : Core.Closure.Failure}
    (found : session.readLiveName name = .ok callee) (missing : session.readLiveName left = .error failure) :
    prepareLivePair session destination name left right = .error failure := by
  simp [prepareLivePair, prepareLiveCall, evalLiveActual, found, missing, bind, Except.bind]

theorem prepareLiveCall_calleeError {session : Core.Module.Functions.Session}
    {destination : Core.Module.Functions.Destination} {name : String}
    {actuals : List LinkedDescriptor.LiveActual} {failure : Core.Closure.Failure}
    (missing : session.readLiveName name = .error failure) :
    prepareLiveCall session destination name actuals = .error failure := by
  simp [prepareLiveCall, missing, bind, Except.bind]

theorem prepareLiveCall_firstError {session : Core.Module.Functions.Session}
    {destination : Core.Module.Functions.Destination} {name : String} {callee : Core.Closure.Value}
    {first : LinkedDescriptor.LiveActual} {rest : List LinkedDescriptor.LiveActual} {failure : Core.Closure.Failure}
    (found : session.readLiveName name = .ok callee) (failed : evalLiveActual session first = .error failure) :
    prepareLiveCall session destination name (first :: rest) = .error failure := by
  simp [prepareLiveCall, found, failed, bind, Except.bind]

/-- The saved lambda wrapper preserves the exact operand order through
linking and selects the existing fresh tuple executor operand. -/
theorem lower_retainedLambdaTuple {layout : Core.Closure.Layout} (tree : Source.ScopeTree) (next : Nat)
    (items : List (Core.Closure.TupleItem layout)) :
    (Compile.Closure.Run.lowerCode
      (Compile.Closure.Link.linkBody next tree (retainSavedLambdaResult (.ret (.tuple items)))).code).map Subtype.val =
        some (.ret (.trackedTuple items false)) := rfl

/-- A checked saved-default action publishes the usual lexical code reference
and keeps the exact saved suffix in that row, with no collector/nullary mark. -/
theorem lower_savedPositionals_head {scope : Source.Scope} (tree child : Source.ScopeTree)
    (name : String) (reference : GlobalReference scope name) (next : Nat)
    (parameters : Core.Closure.Parameters (Compile.Closure.frameLayout child.scope))
    (saved : Core.Closure.Call.PositionalDefaults parameters)
    (code : Compile.Closure.Body.Code (Compile.Closure.frameLayout child.scope))
    (rest : List (Action scope)) (manifest : Option LocalModules.Manifest)
    (captures : (Compile.Closure.frameLayout child.scope).captures = 0)
    (fixedNames : Option (List String)) (instructions : List (Instruction scope)) (blocks : List Compile.Closure.Link.Block)
    (tail : lowerInstructions tree (next + 1 + (Compile.Closure.Link.linkBody (next + 1) tree code).children.length)
      rest manifest = .ok (instructions, blocks)) :
    let nested := Compile.Closure.Link.linkBody (next + 1) tree code
    let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨_, {
      parameters, body := nested.code, savedPositionals := some saved, fixedNames }⟩⟩
    lowerInstructions tree next (.define name reference child parameters code none false (some saved) fixedNames :: rest) manifest =
      .ok (.publish name ⟨⟨next, Compile.Closure.frameLayout child.scope⟩, captures⟩ :: instructions,
        ((root.withFreeVars tree).withCellVars tree).withCodeNames tree :: (nested.children ++ blocks)) := by
  simp [lowerInstructions, captures, initializeKeywordDefault, tail, pure]
  rfl

/-- Saved positional values do not bypass the module capture guard. -/
theorem lower_savedPositionals_captureRefusal {scope : Source.Scope} (tree child : Source.ScopeTree)
    (name : String) (reference : GlobalReference scope name) (next : Nat)
    (parameters : Core.Closure.Parameters (Compile.Closure.frameLayout child.scope))
    (saved : Core.Closure.Call.PositionalDefaults parameters)
    (code : Compile.Closure.Body.Code (Compile.Closure.frameLayout child.scope))
    (rest : List (Action scope)) (manifest : Option LocalModules.Manifest)
    (captures : (Compile.Closure.frameLayout child.scope).captures ≠ 0) :
    lowerInstructions tree next (.define name reference child parameters code none false (some saved) :: rest) manifest =
      .error (.incomingCaptures child.scope.context.path) := by
  simp [lowerInstructions, captures]
  rfl

/-- The existing publication step installs the descriptor without entering it,
allocating a frame, or changing the reached heap. -/
theorem advance_publication {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (name : String) (function : Core.Module.Functions.TopFunction)
    (rest : List (Instruction scope)) {definition}
    (resolved : Core.Closure.Dispatch.Resolves table function.ref definition) :
    advance table (.ready session (.publish name function :: rest)) =
      ([], afterPublication (session.bindGlobal name function.value) name function rest) := by
  rw [advance, session.publish_iff.mpr ⟨⟨definition, resolved⟩, rfl⟩]

/-- On failure the module gets exactly the hook's reached session, without
any write from the class statement to the destination. -/
theorem settleClassStatement_error {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (destination : String) (rest : List (Instruction scope))
    (failure : Core.Closure.Executor.ClassStatement.Stop) (heap : Core.Closure.Heap) :
    settleClassStatement session destination rest (.error failure heap) =
      .finished (session.reached heap)
        (classStatementFailure failure) := rfl

/-- Preparation allocates exactly one list, even when the middle is empty.
The ordered writes use that very object and do not allocate replacements. -/
theorem prepareResidual_exact {H : Type} (ops : Core.Closure.Executor.Preparation H) (heap : H)
    (plan : StarredResidual.Plan) :
    let value := Core.Closure.Value.flatList ⟨(ops.project heap).next,
      plan.residual.map Core.Module.TupleDispatch.Element.int⟩
    prepareResidualWith ops heap plan = .ok (residualWrites plan value) (ops.allocate heap value) := rfl

/-- Enter a lazy message assertion without executing either the term chain or
message. A prefix ending at this transition retains the original session state. -/
theorem advance_listTupleAssertion {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test left right : TextAssertion.Input)
    (tail : List (Instruction scope)) :
    let plan := TextAssertion.Plan.assertion test (some (.listPairTuple left right))
    advance table (.ready session (.textAssertion plan :: tail)) =
      ([], .calling (prepareTextAssertion session plan) tail) := rfl

/-- The finite module cursor enters exactly the same reached assertion state. -/
theorem advanceFinite_listTupleAssertion {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (test left right : TextAssertion.Input)
    (tail : List (Instruction scope)) :
    let plan := TextAssertion.Plan.assertion test (some (.listPairTuple left right))
    advanceFinite rows (.ready session (.textAssertion plan :: tail)) =
      advance rows.project (.ready session (.textAssertion plan :: tail)) := rfl

/-- The checked consumer uses the same iterator and reached heap with
projected finite code rows, including the exhaustion or refusal boundary. -/
theorem advanceFinite_identityList {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (plan : Core.Closure.Executor.IdentityList.Assertion)
    (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.assertIdentityList plan :: tail)) =
      advance rows.project (.ready session (.assertIdentityList plan :: tail)) := rfl

/-- The ordered helper arguments also use the projected iterator state. -/
theorem advanceFinite_callIdentityList {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (plan : Core.Closure.Executor.IdentityList.EqualityCall)
    (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.callIdentityList plan :: tail)) =
      advance rows.project (.ready session (.callIdentityList plan :: tail)) := rfl

/-- The finite runner preserves all entry events and the reached module
state, including the keyword dictionary's identity. -/
theorem advanceFinite_callKeywordCollector {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (consumer : KeywordCollector.Consumer)
    (fn : Core.Module.Functions.TopFunction) (inputs : List (String × Core.Module.Dictionary.Argument))
    (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.callKeywordCollector consumer fn inputs :: tail)) =
      advance rows.project (.ready session (.callKeywordCollector consumer fn inputs :: tail)) := rfl

theorem advanceFinite_assertImmediateLambda {scope : Source.Scope}
    (rows : Core.Closure.Finite.Executor.CodeRows) (session : Core.Module.Functions.Session)
    (fn : Core.Module.Functions.TopFunction) (arguments : List Core.Module.Functions.Operand)
    (expected : Core.Module.Functions.Operand) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.assertImmediateLambda fn arguments expected :: tail)) =
      ([], .calling (prepareImmediateLambdaAssertion session fn arguments expected) tail) := rfl

theorem finishDecoration_failed {scope : Source.Scope} (session : Core.Module.Functions.Session) (name : String)
    (rest : List (Instruction scope)) (stop : DecoratedDefinition.Stop) (reached : DecoratedDefinition.Reached) :
    finishDecoration session name rest (.error stop reached) =
      (reached.events, .finished
        (session.reached reached.heap) (decorationFailure stop)) := rfl

theorem advanceFinite_decoration {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (name : String) (target : Core.Module.Functions.TopFunction)
    (decorators : List DecoratedDefinition.Operand) (rest : List (Instruction scope)) :
    advanceFinite rows (.ready session (.decorate name target decorators :: rest)) =
      runDecoration rows.project (finiteDecorationRunner rows) session name target decorators rest := rfl

theorem finiteDecorationRunner_project (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (destination : Core.Module.Functions.Destination)
    (callee : Core.Module.Functions.Operand) (arguments : List Core.Module.Functions.Operand) (fuel : Nat)
    (bounded : ∀ address, session.heap.next ≤ address → session.heap.contents address = none) :
    finiteDecorationRunner rows (session.prepareCall destination callee arguments) fuel =
      DecoratedDefinition.ordinaryRunner rows.project (session.prepareCall destination callee arguments) fuel := by
  unfold finiteDecorationRunner DecoratedDefinition.ordinaryRunner Core.Module.Functions.Session.prepareCall
    Core.Module.Functions.Invocation.runPrefix
  simp only
  rw [Core.Closure.Finite.Executor.runPrefixWith_project]
  simp only [Core.Closure.Finite.Executor.State.project, SelectedTupleEquality.finiteHeap_project _ bounded]

theorem advanceFinite_returnedAttributeStore {scope : Source.Scope}
    (rows : Core.Closure.Finite.Executor.CodeRows) (session : Core.Module.Functions.Session)
    (source receiver : Argument) (field : String) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.itemMutation (.storeAttribute source receiver field) :: tail)) =
      ([], startFiniteChain (prepareItemMutation session (.storeAttribute source receiver field)) tail) := rfl

theorem advanceFinite_proxyMembership {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (test : ProxyMembership.Test scope) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.proxyMembership test :: tail)) =
      advance rows.project (.ready session (.proxyMembership test :: tail)) := rfl

theorem advanceFinite_truthRaise {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (plan : TruthRaise.Plan scope) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.truthRaise plan :: tail)) =
      advance rows.project (.ready session (.truthRaise plan :: tail)) := rfl

theorem advanceFinite_classMethodChain {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (read : Attribute) (arguments : List Argument)
    (tail : List (Instruction scope)) :
    ∃ active, advanceFinite rows (.ready session (.classMethodChain read arguments :: tail)) =
      ([], .callingFinite (prepareClassMethodChain session read arguments) active tail) := ⟨_, rfl⟩

/-- One actual finite executor step agrees with the ordinary step before
settlement. If it has not finished, retain the finite continuation. -/
theorem advanceFinite_callingFinite_project {scope : Source.Scope}
    (rows : Core.Closure.Finite.Executor.CodeRows) (invocation : Core.Module.Functions.Invocation)
    (active : Core.Closure.Finite.Executor.State) (tail : List (Instruction scope)) :
    advanceFinite rows (.callingFinite invocation active tail) =
      let reached := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals invocation.classBuilder 1 active
      let ordinary := { invocation with state := active.project }.runPrefix rows.project 1
      (ordinary.1, settleModuleCall ordinary.2 tail (.callingFinite invocation reached.2 tail)) :=
  congrArg (fun result => (result.1,
    settleModuleCall { invocation with state := result.2 } tail (.callingFinite invocation
      (Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals invocation.classBuilder 1 active).2 tail)))
    (Core.Closure.Finite.Executor.runPrefixWith_project rows invocation.globals invocation.classBuilder 1 active)

theorem advanceFinite_callFixedKeywordCollector {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (site : FixedKeywordCollector.CallSite) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.callFixedKeywordCollector site :: tail)) =
      advance rows.project (.ready session (.callFixedKeywordCollector site :: tail)) := rfl

theorem advanceFinite_publishKeywordCollector {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (name : String) (fn : Core.Module.Functions.TopFunction)
    (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.publishKeywordCollector name fn :: tail)) =
      advance rows.project (.ready session (.publishKeywordCollector name fn :: tail)) := rfl

theorem prepareFixedKeywordCollector_preparation_failure (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session)
    (selected : Option Core.Closure.Value) (inputs : Core.Closure.Call.KeywordSpread.Inputs)
    (read : String → Except Core.Closure.Failure Core.Closure.Value) (failure : Core.Closure.Failure) (heap : Core.Closure.Heap)
    (failed : Core.Closure.Executor.KeywordSpread.prepare read (fixedKeywordQualifiedName table session.heap selected)
      inputs session.heap = .error failure heap) :
    prepareFixedKeywordCollector table session selected inputs read = .error failure heap := by
  simp [prepareFixedKeywordCollector, failed]

theorem advanceFinite_checkMappingTupleIndex {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (site : FixedKeywordCollector.Indexed) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.checkMappingTupleIndex site :: tail)) =
      advance rows.project (.ready session (.checkMappingTupleIndex site :: tail)) := rfl

/-- The reached binding step is shared by Ordinary and Finite. -/
theorem advanceFinite_residual {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (plan : StarredResidual.Plan) (tail : List (Instruction scope)) :
    advanceFinite rows (.ready session (.starredResidual plan :: tail)) =
      advance rows.project (.ready session (.starredResidual plan :: tail)) := rfl

/-- Publication uses the actual returned value after replaying reached writes. -/
theorem settleClassStatement_success {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (destination : String) (rest : List (Instruction scope))
    (value : Core.Closure.Value) (heap : Core.Closure.Heap) :
    settleClassStatement session destination rest (.ok value heap) =
      .ready ((session.reached heap).bindGlobal
        destination value) rest := rfl

/-- The original Ordinary nested call saves the outer descriptor first,
then calls the inner function once, evaluates the expected integer and
invokes the saved descriptor. This is the same program in Finite. -/
theorem prepareSavedHelperActual_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (outer inner : String) (inputs : List Core.Module.Functions.Operand) (expected : Int) :
    let frame : Core.Closure.Frame ⟨4, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let slot (index : Fin 4) : Core.Closure.Slot ⟨4, 0, 0⟩ := .local index
    let body : Core.Closure.Executor.Body ⟨4, 0, 0⟩ :=
      .store (slot 0) (.readGlobal outer) <|
      .call (slot 2) (.readGlobal inner) (inputs.map Core.Module.Functions.Operand.lower) <|
      .store (slot 3) (.literal (.int expected)) <|
      .call (slot 1) (.read (slot 0)) [.read (slot 2), .read (slot 3)] (.ret (.read (slot 1)))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (prepareNestedCall { session with heap := heap.project } .discard outer
      [.call inner inputs, .scalar (.literal (.int expected))]).runPrefix rows.project fuel
    (finite.1, finite.2.project) = (ordinary.1, ordinary.2.state) :=
  Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel _

/-- Both calls and the equality continuation have the ordinary finite
prefix projection, using only private slots for the intermediate values. -/
theorem prepareChainedAssertion_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (factory : String) (expected : Core.Module.Functions.Operand) :
    let frame : Core.Closure.Frame ⟨3, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let left : Core.Closure.Slot ⟨3, 0, 0⟩ := .local 0
    let right : Core.Closure.Slot ⟨3, 0, 0⟩ := .local 1
    let body : Core.Closure.Executor.Body ⟨3, 0, 0⟩ := .call left (.readGlobal factory) [] <|
      .call left (.read left) [] <| .store right expected.lower (.ret (.scalarEquality (.slot left) (.slot right)))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (prepareCallAssertion { session with heap := heap.project }
      ⟨.chainedNullary factory, .equal expected⟩).runPrefix rows.project fuel
    (finite.1, finite.2.project) = (ordinary.1, ordinary.2.state) :=
  Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel _

/-- The failure arm uses the same call/return transitions in the finite
executor, with its real result and reached heap. -/
theorem prepareAssertionMessage_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (factory : String) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let saved : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ := .call saved (.readGlobal factory) [] <|
      .call saved (.read saved) [] (.ret (.read saved))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (prepareAssertionMessage { session with heap := heap.project } factory).runPrefix rows.project fuel
    (finite.1, finite.2.project) = (ordinary.1, ordinary.2.state) :=
  Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel _

theorem prepareStarredListAssertion_live (session : Core.Module.Functions.Session)
    {callee spread : String} {selected : Core.Closure.Value} {object : Core.Closure.FlatList}
    {contents : List Core.Module.TupleDispatch.Element}
    (target : session.heap.lookupGlobal session.globals callee = some selected)
    (argument : session.heap.lookupGlobal session.globals spread = some (.flatList object))
    (live : session.heap.flatListContents? object = some contents) (bounded : contents.length ≤ 8) :
    prepareStarredListAssertion session callee spread =
      .ok (session.prepareCall .discard (.literal selected)
        (contents.map fun item => .literal (Core.Closure.Value.ofTupleElement item))) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.prepareStarredCall_live
    session _ target argument live bounded

/-- A live list uses exactly the same invocation as the starred assertion,
with the existing Ordinary/Finite prefix projection. -/
theorem prepareProtectedStarredDiscard_live (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable)
    {callee spread : String} {selected : Core.Closure.Value} {object : Core.Closure.FlatList}
    {contents : List Core.Module.TupleDispatch.Element}
    (target : session.heap.lookupGlobal session.globals callee = some selected)
    (argument : session.heap.lookupGlobal session.globals spread = some (.flatList object))
    (live : session.heap.flatListContents? object = some contents) (bounded : contents.length ≤ 8) :
    prepareProtectedStarredDiscard session table callee (.inl spread) =
      .ok (session.prepareCall .discard (.literal selected)
        (contents.map fun item => .literal (Core.Closure.Value.ofTupleElement item))) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.prepareStarredCall_live
    session _ target argument live bounded

theorem prepareProtectedStarredDiscard_scalar (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) {name : String} {closure : Core.Closure.Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (target : session.heap.lookupGlobal session.globals name = some (.function closure))
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (value : Core.Module.Value) :
    prepareProtectedStarredDiscard session table name (.inr value) =
      .error (.raised (.starredArgumentNotIterable closure value)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.prepareProtectedStarredDiscard_scalar
    session table target resolved value

/-- A failed preparation emits no call event and uses the existing reached
session and live-handler dispatch. -/
theorem advanceTry_starredPreparationError {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (rest : List (TryStep scope)) (phase : TryPhase scope)
    {callee : String} {spread : Sum String Core.Module.Value} {error : Completion}
    (failed : prepareProtectedStarredDiscard session table callee spread = .error error) :
    advanceTry table (.suite session (.starredDiscard callee spread :: rest) phase) =
      ([], finishTrySuite session error phase) := by simp [advanceTry, failed]

/-- Preparation cannot report binding failure before the callee is read. -/
theorem prepareKeywordInputs_missingCallee (session : Core.Module.Functions.Session)
    {callee : String} (input : Sum String Int)
    (missing : session.heap.lookupGlobal session.globals callee = none) :
    prepareKeywordInputs session callee input = .error (.nameError callee) := by
  simp [prepareKeywordInputs, missing]
  rfl

theorem prepareKeywordInputs_missingActual (session : Core.Module.Functions.Session)
    {callee name : String} {selected : Core.Closure.Value}
    (target : session.heap.lookupGlobal session.globals callee = some selected)
    (missing : session.heap.lookupGlobal session.globals name = none) :
    prepareKeywordInputs session callee (.inl name) = .error (.nameError name) := by
  simp [prepareKeywordInputs, target, missing]
  rfl

/-- The resolved row witnesses a genuinely empty parameter list. An
already prepared actual cannot be bound, but the original descriptor survives. -/
theorem prepareProtectedKeywordDiscard_unexpected (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) {callee : String} (keyword : String) {input : Sum String Int}
    {closure : Core.Closure.Function} {actual : Core.Closure.Value}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (prepared : prepareKeywordInputs session callee input = .ok (.function closure, actual))
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (signature : definition.exactNullary = true) (slots : definition.parameters.slots = [])
    (fixed : definition.collectPositionals = false) (noDefaults : definition.savedPositionals = none)
    (live : Core.Closure.Call.firstDangling closure session.heap = none) :
    prepareProtectedKeywordDiscard table session callee keyword input = .raised (.unexpectedKeyword closure keyword) := by
  simp [prepareProtectedKeywordDiscard, prepared, rejectNullaryKeyword, resolved, signature, slots, fixed, noDefaults, live]

/-- Keyword rejection does not enter the executor. Handler selection reads
back the actual reached overlay before matching or reraising the completion. -/
theorem advanceTry_keywordDiscard {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (rest : List (TryStep scope)) (phase : TryPhase scope)
    (callee keyword : String) (input : Sum String Int) :
    let reached := session.reached session.heap
    let completion := prepareProtectedKeywordDiscard table session callee keyword input
    advanceTry table (.suite session (.keywordDiscard callee keyword input :: rest) phase) =
      ([], finishTrySuite reached completion phase) := rfl

theorem matchHandler_unexpectedKeyword (session : Core.Module.Functions.Session)
    (closure : Core.Closure.Function) (keyword filter : String) :
    matchHandler session (.raised (.unexpectedKeyword closure keyword)) filter =
      (ExceptionalTry.matchClass session.globals handlerClass .typeError filter).mapError
        (fun failure => failure.elim .scalarProfile .raised) := rfl

theorem bindCaught_unexpectedKeyword_refused (session : Core.Module.Functions.Session)
    (closure : Core.Closure.Function) (keyword target : String) :
    bindCaught session target (.raised (.unexpectedKeyword closure keyword)) = .error .scalarProfile := rfl

theorem finishTrySuite_starredRefusal {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (handlers : List (ExceptionalTry.Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope)) :
    finishTrySuite session .scalarProfile (.body handlers otherwise cleanup) = .done session .scalarProfile := rfl

theorem prepareStarredListAssertion_missingCallee (session : Core.Module.Functions.Session) {callee spread : String}
    (missing : session.heap.lookupGlobal session.globals callee = none) :
    prepareStarredListAssertion session callee spread = .error (.raised (.nameError callee)) := by
  simp [prepareStarredListAssertion, prepareStarredCall, missing]

theorem prepareStarredListAssertion_missingSpread (session : Core.Module.Functions.Session)
    {callee spread : String} {selected : Core.Closure.Value}
    (target : session.heap.lookupGlobal session.globals callee = some selected)
    (missing : session.heap.lookupGlobal session.globals spread = none) :
    prepareStarredListAssertion session callee spread = .error (.raised (.nameError spread)) := by
  simp [prepareStarredListAssertion, prepareStarredCall, target, missing]

/-- After live-list preparation, the Ordinary call with the actual values
runs the same labelled prefix as its finite caller and binder. -/
theorem starredListInvocation_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (selected : Core.Closure.Value) (contents : List Core.Module.TupleDispatch.Element) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let result : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let actuals := contents.map fun item => Core.Module.Functions.Operand.literal (Core.Closure.Value.ofTupleElement item)
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ :=
      .call result (.literal selected) (actuals.map Core.Module.Functions.Operand.lower) (.ret (.read result))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (({ session with heap := heap.project }).prepareCall .discard (.literal selected) actuals).runPrefix rows.project fuel
    (finite.1, finite.2.project) = (ordinary.1, ordinary.2.state) :=
  Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel _

-- This includes argument preparation, the existing binder (including any
-- collector allocation), body execution, and actual return or fault.
theorem positionalNoneInvocation_project (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (callee : String) (actuals : List Int) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let result : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ := .call result (.readGlobal callee)
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) (.ret (.read result))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let ordinary := (({ session with heap := heap.project }).prepareCall .discard (.readGlobal callee)
      (positionalIntOperands actuals)).runPrefix rows.project fuel
    (finite.1, finite.2.project) = (ordinary.1, ordinary.2.state) :=
  Core.Closure.Finite.Executor.runPrefixWith_project rows session.globals session.classBuilder fuel _

/-- Apply the same return/raise/fault settlement to the projected reached
state. This compares the whole residual session, not a reconstructed value. -/
theorem positionalNoneSettlement_project {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (heap : Core.Closure.Finite.HeapTable) (rows : Core.Closure.Finite.Executor.CodeRows)
    (fuel : Nat) (callee : String) (actuals : List Int) (rest : List (Instruction scope)) :
    let frame : Core.Closure.Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
    let result : Core.Closure.Slot ⟨1, 0, 0⟩ := .local 0
    let body : Core.Closure.Executor.Body ⟨1, 0, 0⟩ := .call result (.readGlobal callee)
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) (.ret (.read result))
    let finite := Core.Closure.Finite.Executor.runPrefixWith rows session.globals session.classBuilder fuel
      (.running ⟨heap, frame⟩ body [])
    let invocation := preparePositionalNoneAssertion { session with heap := heap.project } callee actuals
    let settle := fun call : Core.Module.Functions.Invocation =>
      call.finish?.map (settleChainedAssertion .returnedNone rest)
    settle { invocation with state := finite.2.project } =
      settle (invocation.runPrefix rows.project fuel).2 := by
  have reached := congrArg Prod.snd (positionalNoneInvocation_project session heap rows fuel callee actuals)
  dsimp only at reached ⊢
  rw [reached]; rfl

/-- The live read precedes the ordered literal vector; neither can change
heap state before the existing dispatcher sees the prepared inputs. -/
theorem preparePositionalNoneInputs {layout : Core.Closure.Layout} (session : Core.Module.Functions.Session)
    (frame : Core.Closure.Frame layout) (callee : String) (actuals : List Int) :
    Core.Closure.Executor.evalCallIn session.globals session.heap frame (.readGlobal callee)
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
      match session.heap.lookupGlobal session.globals callee with
      | none => .error (.defined (.nameError callee)) session.heap
      | some saved => .ok (saved, actuals.map Core.Closure.Value.int) session.heap :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.preparePositionalNoneInputs session frame callee actuals

theorem settleStarredListAssertion_none {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (rest : List (Instruction scope)) :
    settleChainedAssertion .returnedNone rest ⟨.returned .none, session⟩ = .ready session rest := rfl

theorem settleStarredListAssertion_other {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (rest : List (Instruction scope)) (value : Core.Closure.Value) (other : value ≠ .none) :
    settleChainedAssertion .returnedNone rest ⟨.returned value, session⟩ = .finished session .assertionError := by
  cases value <;> simp_all [settleChainedAssertion, isStarredListNone]

theorem settleChainedAssertion_true {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (factory : String) (rest : List (Instruction scope)) :
    settleChainedAssertion (.condition factory) rest ⟨.returned (.bool true), session⟩ =
      .ready session rest := rfl

theorem settleChainedAssertion_false {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (factory : String) (rest : List (Instruction scope)) :
    settleChainedAssertion (.condition factory) rest ⟨.returned (.bool false), session⟩ =
      .callingAssertion (prepareAssertionMessage session factory) .message rest := rfl

theorem settleChainedAssertion_raised {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (stage : AssertionStage) (rest : List (Instruction scope)) (error : Core.Closure.RuntimeError) :
    settleChainedAssertion stage rest ⟨.raised error, session⟩ = .finished session (.raised error) := rfl

theorem settleChainedAssertion_fault {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (stage : AssertionStage) (rest : List (Instruction scope)) (fault : Core.Closure.Executor.Fault) :
    settleChainedAssertion stage rest ⟨.fault fault, session⟩ = .finished session (.executorFault fault) := rfl

theorem settleChainedAssertion_explicitNone {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (rest : List (Instruction scope)) :
    settleChainedAssertion .message rest ⟨.returned .none, session⟩ =
      .finished session (.raised (.raisedInstance (.assertionScalar .none))) := rfl

/-- A dictionary payload points to the very same live object. -/
theorem settleChainedAssertion_dictionary {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (rest : List (Instruction scope)) (object : Core.Module.Dictionary.Object)
    (entries : List Core.Module.Dictionary.Entry) (live : session.heap.dictionaryEntries? object = some entries) :
    settleChainedAssertion .message rest ⟨.returned (.dictionary object), session⟩ =
      .finished session (.raised (.raisedInstance (.assertionDictionary object))) := by
  simp [settleChainedAssertion, Core.Closure.Value.assertionArgument?, live]

theorem settleChainedAssertion_unsupported {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (rest : List (Instruction scope)) (value : Core.Closure.Value)
    (outside : value.assertionArgument? session.heap = none) :
    settleChainedAssertion .message rest ⟨.returned value, session⟩ =
      .finished session (.executorFault .unsupportedAssertionMessage) := by
  simp [settleChainedAssertion, outside]

/-- Missing target lookup faults in the first native step, before the
RHS can enter a call or change the heap. -/
theorem augAssign_missing_target (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (name : String) (op : Core.Closure.IntegerAugment)
    (right : Argument) (missing : session.heap.lookupGlobal session.globals name = none)
    (trackTuple : Bool := false) :
    ((prepareAugmentedAssignment session name op right trackTuple).runPrefix table 1).2.state =
      .delivering session.heap [] (.error (.nameError name)) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.augAssign_missing_target
    session table name op right trackTuple missing

theorem callOperand_numericArgument (scope : Source.Scope) (result : NumericArgument.Result) :
    callOperand? (result.operand scope) = some (.literal (match result with
      | .integer value => .int value
      | .boolean value => .bool value)) := by
  cases result <;> rfl

theorem callOperand_literalBooleanEquality {scope : Source.Scope}
    (session : Core.Module.Functions.Session) (left right : Bool) :
    let operand : Operand scope := .binary .equal (.boolean left) (.boolean right)
    callOperand? operand = some (.literal (.bool (left == right))) ∧
      evaluate session operand = .ok (.bool (left == right)) := by
  refine ⟨rfl, ?_⟩
  simp only [evaluate]
  cases left <;> cases right <;> rfl

theorem advanceListDisplayCall_missing {scope : Source.Scope}
    (session : Core.Module.Functions.Session) (destination : Core.Module.Functions.Destination)
    (display : ListDisplay.Display) (rest : List (Instruction scope)) {name : String}
    (missing : session.globals name = none) :
    advanceListDisplayCall session destination name display rest = .finished session (.raised (.nameError name)) := by
  simp [advanceListDisplayCall, missing]

theorem advanceListDisplayCall_negated {scope : Source.Scope}
    (session : Core.Module.Functions.Session) (destination : Core.Module.Functions.Destination)
    (items : List ListDisplay.Item) (rest : List (Instruction scope))
    {name : String} {callee : Core.Closure.Value} {contents : List Core.Module.Value}
    (resolved : session.globals name = some callee)
    (evaluated : items.mapM (ListDisplay.Item.eval (readListItem session)) = .ok contents) :
    advanceListDisplayCall session destination name ⟨items, true⟩ rest =
      .calling ({ session with lists := (session.lists.allocate contents).2 }.prepareCall
        destination (.literal callee) [.literal (.bool contents.isEmpty)]) rest := by
  simp [advanceListDisplayCall, usesLiveList, resolved, ListDisplay.Display.prepare,
    evaluated, Core.Module.ListHeap.allocate]

theorem retainTupleOrigins_unobserved {scope : Source.Scope} (instructions : List (Instruction scope))
    (unobserved : instructions.any Instruction.observesTupleIdentity = false) :
    retainTupleOrigins instructions = instructions := by
  simp [retainTupleOrigins, unobserved]

theorem seed_lookup (globals : Core.Module.Globals) (heap : Core.Closure.Heap) (name : String) :
    (seed globals heap).globals name = (globals.lookup name).map embed := rfl

theorem evaluate_conditionalResult {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (operand : Operand scope) : evaluate session operand.conditionalResult = evaluate session operand := by
  cases operand with
  | boolean value => cases value <;> simp [Operand.conditionalResult, Operand.booleanResult, evaluate] <;> rfl
  | _ => rfl

theorem evaluate_scalarResult {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (value : Core.Module.Value) : evaluate session (Operand.scalarResult (scope := scope) value) = .ok (embed value) := by
  cases value with
  | int value => simp [Operand.scalarResult, evaluate, embed]
  | bool value => simpa [Operand.scalarResult, Operand.conditionalResult, evaluate, embed] using
      (evaluate_conditionalResult (scope := scope) session (.boolean value))
  | none => simp [Operand.scalarResult, evaluate, embed]

theorem advance_scalarResultAssign {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (name : Source.Name) (reference : GlobalReference scope name)
    (value : Core.Module.Value) (rest : List (Instruction scope)) :
    advance table (.ready session (.scalar (.assign name reference (.scalarResult value)) :: rest)) =
      ([], .ready (session.bindGlobal name (embed value)) rest) := by
  simp only [advance, scalarStep, evaluate_scalarResult, Except.map]

theorem assertOperand_scalarResult {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (value : Core.Module.Value) (expected : Bool) (rest : List (Instruction scope)) :
    assertOperand session (.scalarResult value) expected rest =
      (if value.truth = expected then .ready session rest else .finished session .assertionError) := by
  have truth : Core.Module.Functions.truth (embed value) session.heap = value.truth := by cases value <;> rfl
  by_cases holds : value.truth = expected <;>
    simp [assertOperand, checkAssertion, evaluate_scalarResult, Except.bind, truth, holds]

/-- Both module cursors run the guard at the same step, before deciding
whether to continue with the reached heap. -/
theorem advanceFinite_listIdentityGuard {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (guard : ListIdentity.Guard scope) (rest : List (Instruction scope)) :
    advanceFinite rows (.ready session (.listIdentityGuard guard :: rest)) =
      advance rows.project (.ready session (.listIdentityGuard guard :: rest)) := rfl

/-- Loop transitions, including text stores, guards, and cleanup, do not
inspect code rows. Both module runners keep the same live cursor and state. -/
theorem advanceFinite_tupleFor {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (progress : TupleFor.Progress scope Completion)
    (rest : List (Instruction scope)) :
    advanceFinite rows (.ready session (.tupleFor progress :: rest)) =
      advance rows.project (.ready session (.tupleFor progress :: rest)) := rfl

theorem advance_textSliceGuard {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : TextSlice.Guard) (rest : List (Instruction scope)) :
    advance table (.ready session (.textSliceGuard test :: rest)) =
      ([], match checkTextSliceGuard session test with
        | .ok () => .ready session rest
        | .error error => .finished session error) := rfl

theorem advance_bindText {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (name : Source.Name)
    (value : Core.Text) (rest : List (Instruction scope)) :
    advance table (.ready session (.bindText name value :: rest)) =
      ([], .ready (session.bindGlobal name (.text value)) rest) := rfl

theorem advance_readAssign {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) {name source : Source.Name}
    (target : GlobalReference scope name) (reference : GlobalReference scope source)
    (rest : List (Instruction scope)) :
    advance table (.ready session (.scalar (.assign name target (.read source reference)) :: rest)) =
      ([], match session.globals source with
        | some value => .ready (session.bindGlobal name value) rest
        | none => .finished session (.raised (.nameError source))) := by
  cases found : session.globals source <;> simp [advance, scalarStep, evaluate, found, Except.map]

theorem advance_bindDictionary {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (name : String) (display : List Core.Module.Dictionary.Entry)
    (rest : List (Instruction scope)) :
    let (object, heap) := session.heap.materializeDictionary display
    advance table (.ready session (.bindDictionary name display :: rest)) =
      ([], .ready { session.bindGlobal name (.dictionary object) with heap } rest) := rfl

theorem prepareNestedCall_missing {session : Core.Module.Functions.Session}
    (table : Core.Closure.Executor.CodeTable) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List Argument)
    (missing : session.heap.lookupGlobal session.globals name = none) :
    let invocation := prepareNestedCall session destination name arguments
    Core.Closure.Executor.advanceIn table invocation.globals invocation.state =
      some (none, .delivering session.heap [] (.error (.nameError name))) := by
  simp [prepareNestedCall, prepareNestedCallWith, prepareNestedCallThen, Core.Module.Functions.Session.invocation,
    Core.Closure.Executor.advanceIn, Core.Closure.Executor.advanceWith,
    Core.Closure.Executor.Operand.prepareIn,
    Core.Closure.Executor.Operand.evalWith, Core.Closure.Executor.readHeap,
    Core.Closure.Executor.Preparation.ordinary, Core.Closure.Executor.NameRead.evalIn, Core.Closure.Executor.withHeap, Core.Closure.Executor.fail, missing]

theorem advance_clearDictionary_ok {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    {session : Core.Module.Functions.Session} {target : Option String} {call : Core.Module.Dictionary.Clear}
    {heap : Core.Closure.Heap} (rest : List (Instruction scope))
    (cleared : Core.Closure.clearDictionary session.heap
      (fun name => (session.globals name).map Core.Closure.Value.dictionaryRead) call = .ok heap) :
    let reached := { session with heap }
    advance table (.ready session (.clearDictionary target call :: rest)) =
      ([.complete (.ok .none)], .ready (target.elim reached fun name => reached.bindGlobal name .none) rest) := by
  simp [advance, cleared]

theorem advance_clearDictionary_error {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    {session : Core.Module.Functions.Session} {target : Option String} {call : Core.Module.Dictionary.Clear}
    {error : Core.Module.Dictionary.Failure} (rest : List (Instruction scope))
    (failed : Core.Closure.clearDictionary session.heap
      (fun name => (session.globals name).map Core.Closure.Value.dictionaryRead) call = .error error) :
    let events : List Core.Closure.Executor.Event := match error with
      | .clearArity actual => [.complete (.error (.positionalArity 0 actual))]
      | _ => []
    advance table (.ready session (.clearDictionary target call :: rest)) =
      (events, .finished session (operandFailure (Core.Closure.dictionaryFailure error))) := by
  cases error <;> simp [advance, failed]

theorem advance_bindTuple_ok {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    {session : Core.Module.Functions.Session} {name : String} {items : List Core.Closure.GlobalTupleItem} {trackClosed : Bool}
    {values : List Core.Module.TupleDispatch.Element} {rest : List (Instruction scope)}
    (evaluated : evaluateTuple session items = .ok values) :
    let (value, heap) := session.heap.materializeModuleTuple items values trackClosed
    advance table (.ready session (.bindTuple name items trackClosed :: rest)) =
      ([], .ready ({ session with heap := heap }.bindGlobal name value) rest) := by
  simp [advance, bindTuple, evaluated]

theorem advance_bindTuple_failure {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    {session : Core.Module.Functions.Session} {name : String} {items : List Core.Closure.GlobalTupleItem} {trackClosed : Bool}
    {error : Completion} {rest : List (Instruction scope)}
    (failed : bindTuple session name items trackClosed = .error error) :
    advance table (.ready session (.bindTuple name items trackClosed :: rest)) = ([], .finished session error) := by
  simp [advance, failed]

theorem advance_conditionalAssign {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (name : Source.Name)
    (reference : GlobalReference scope name) (selected : Operand scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.scalar (.assign name reference selected.conditionalResult) :: rest)) =
      advance table (.ready session (.scalar (.assign name reference selected) :: rest)) := by
  simp only [advance, scalarStep, evaluate_conditionalResult]

theorem advance_conditionalAssert {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (selected : Operand scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.scalar (.assertion selected.conditionalResult) :: rest)) =
      advance table (.ready session (.scalar (.assertion selected) :: rest)) := by
  simp only [advance, scalarStep, checkAssertion, evaluate_conditionalResult]

/-- Scalar actions emit a prefix of scalar instructions and consume no code
keys. Both runners receive the same instructions and linked rows. -/
theorem lowerInstructions_scalarPrefix {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (actions : List (ModuleEntry.Action scope)) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (actions.map .scalar ++ rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (actions.map .scalar ++ instructions, rows) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.lowerInstructions_scalarPrefix tree key actions rest

theorem invoke_current_globals {scope : Source.Scope} (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) (target : Core.Module.Functions.Destination)
    (name : String) (arguments : List Core.Module.Functions.Operand) (remaining : List (Instruction scope)) :
    advance table (.ready session (.call target name arguments :: remaining)) =
      ([], .calling (session.prepareCall target (.readGlobal name) arguments) remaining) := rfl

theorem prepareTupleIdentityCall_missing (session : Core.Module.Functions.Session)
    (destination : Core.Module.Functions.Destination) {name : String} (test : TupleIdentity.Test)
    (missing : session.globals name = none) :
    prepareTupleIdentityCall session destination name test = .error (.raised (.nameError name)) := by
  simp only [prepareTupleIdentityCall, missing, Option.elim]
  rfl

theorem advance_callTupleIdentity_failure {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (destination : Core.Module.Functions.Destination)
    (name : String) (test : TupleIdentity.Test) (rest : List (Instruction scope)) {error : Completion}
    (failed : prepareTupleIdentityCall session destination name test = .error error) :
    advance table (.ready session (.callTupleIdentity destination name test :: rest)) =
      ([], .finished session error) := by
  simp [advance, failed]

theorem tupleFromListDisplay_outer_missing (session : Core.Module.Functions.Session) {name : String}
    (contents : List Core.Module.Value) (remaining : List Argument) (missing : session.globals name = none) :
    tupleFromListDisplayCompletion session contents (some (name, remaining)) =
      (.raised (.nameError name), session.lists) := by
  simp [tupleFromListDisplayCompletion, missing]

theorem tupleFromListDisplay_direct_mask (session : Core.Module.Functions.Session) (contents : List Core.Module.Value)
    (masked : session.globals "tuple" = some .none) :
    tupleFromListDisplayCompletion session contents none =
      (.raised .notCallable, (session.lists.allocate contents).2) := by
  simp [tupleFromListDisplayCompletion, tupleFromListDisplayCompletion.reachedDisplay,
    tupleBinding, masked, (Core.Module.TupleDispatch.constructFromListDisplay_mask session.lists contents).1, TupleChain.runtimeError?]

theorem advance_literalArmBoolean {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (value : Bool) (rest : List (Instruction scope)) :
    advance table (.ready session (.scalar (ModuleEntry.Action.assertion (.boolean value)).inLiteralArm :: rest)) =
      ([], if value then .ready session rest else .finished session .assertionError) := by
  cases value <;> simp [Action.inLiteralArm, advance, scalarStep, checkAssertion, evaluate, Core.Module.Functions.truth, Except.map] <;> rfl

theorem advance_adjacentKeywordDiscard {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (name : String) (value : Int)
    (remaining : List (Instruction scope)) :
    advance table (.ready session (.adjacentKeywordDiscard name value :: remaining)) =
      ([], .calling (session.prepareCall .discard (.readGlobal name) [.literal (.int value)]) remaining) := rfl

theorem lowerInstructions_assertIntegerBuiltin {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (test : IntegerBuiltinTest scope) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (.assertIntegerBuiltin test :: rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (.assertIntegerBuiltin test :: instructions, rows) := by
  rw [lowerInstructions]
  cases lowerInstructions tree key rest with | error _ => rfl | ok result => cases result; rfl

theorem lowerInstructions_assertSequenceLength {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (test : SequenceLengthTest scope) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (.assertSequenceLength test :: rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (.assertSequenceLength test :: instructions, rows) :=
  lowerInstructions_assertIntegerBuiltin tree key test.toIntegerBuiltin rest

theorem advance_assertIntegerBuiltin {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : IntegerBuiltinTest scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.assertIntegerBuiltin test :: rest)) =
      ([], .finished session (match session.globals test.argument.name with
        | none => .raised (.nameError test.argument.name)
        | some (.exceptionClass _) | some (.function _) => .scalarProfile
        | some _ => .raised .notCallable)) := rfl

theorem advance_assertSequenceLength {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : SequenceLengthTest scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.assertSequenceLength test :: rest)) =
      ([], .finished session (match session.globals "len" with
        | none => .raised (.nameError "len")
        | some (.exceptionClass _) | some (.function _) => .scalarProfile
        | some _ => .raised .notCallable)) := rfl

theorem lowerInstructions_assertBoolIdentity {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (test : BoolIdentityTest scope) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (.assertBoolIdentity test :: rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (.assertBoolIdentity test :: instructions, rows) := by
  rw [lowerInstructions]
  cases lowerInstructions tree key rest with | error _ => rfl | ok result => cases result; rfl

theorem advance_assertBoolIdentity {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : BoolIdentityTest scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.assertBoolIdentity test :: rest)) =
      ([], .finished session (boolIdentityCompletion session test)) := rfl

theorem lowerInstructions_assertListConstruction {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (test : ListConstructionTest scope) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (.assertListConstruction test :: rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (.assertListConstruction test :: instructions, rows) := by
  rw [lowerInstructions]
  cases lowerInstructions tree key rest with | error _ => rfl | ok result => cases result; rfl

theorem advance_assertListConstruction {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : ListConstructionTest scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.assertListConstruction test :: rest)) =
      ([], .finished session (match session.globals "list" with
        | none => .raised (.nameError "list")
        | some (.exceptionClass _) | some (.function _) => .scalarProfile
        | some _ => .raised .notCallable)) := rfl

theorem lowerInstructions_assertTupleChain {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (test : TupleChainTest scope) (rest : List (Functions.Action scope)) :
    lowerInstructions tree key (.assertTupleChain test :: rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (.assertTupleChain test :: instructions, rows) := by
  rw [lowerInstructions]
  cases lowerInstructions tree key rest with | error _ => rfl | ok result => cases result; rfl

theorem advance_assertTupleChain {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (test : TupleChainTest scope) (rest : List (Instruction scope)) :
    advance table (.ready session (.assertTupleChain test :: rest)) =
      ([], match checkTupleChain session test with
        | .ok () => .ready session rest
        | .error error => .finished session error) := rfl

theorem advance_assertVarNames {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (receiver : String) (needle : List UInt32)
    (remaining : List (Instruction scope)) :
    advance table (.ready session (.assertVarNames receiver needle :: remaining)) =
      ([], match checkVarNames table session receiver needle with
        | .ok () => .ready session remaining
        | .error completion => .finished session completion) := rfl

theorem advance_assertCodeMetadata {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (session : Core.Module.Functions.Session) (field : CodeMetadata) (receiver : String)
    (needle : List UInt32) (remaining : List (Instruction scope)) :
    advance table (.ready session (.assertCodeMetadata field receiver needle :: remaining)) =
      ([], match checkCodeMetadata table session field receiver needle with
        | .ok () => .ready session remaining
        | .error completion => .finished session completion) := rfl

theorem advanceFinite_assertCodeMetadata {scope : Source.Scope} (rows : Core.Closure.Finite.Executor.CodeRows)
    (session : Core.Module.Functions.Session) (field : CodeMetadata) (receiver : String)
    (needle : List UInt32) (remaining : List (Instruction scope)) :
    advanceFinite rows (.ready session (.assertCodeMetadata field receiver needle :: remaining)) =
      advance rows.project (.ready session (.assertCodeMetadata field receiver needle :: remaining)) := rfl

theorem runPrefix_append {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (first second : Nat) (initial : State scope) :
    let (log, paused) := runPrefix table first initial
    let (tail, residual) := runPrefix table second paused
    runPrefix table (first + second) initial = (log ++ tail, residual) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run.runPrefix_append table first second initial

/-- The saved literal is part of the linked function and consumes no code key. -/
theorem link_keywordDefault {layout : Core.Closure.Layout} (key : Nat) (tree : Source.ScopeTree)
    (code : Compile.Closure.Body.Code layout) (slot : Fin layout.locals) (value : Int) :
    Compile.Closure.Link.linkBody key tree (initializeKeywordDefault code (some (slot, value))) =
      let linked := Compile.Closure.Link.linkBody key tree code
      ⟨.assign (.local slot) (.integer value) linked.code, linked.children⟩ := rfl

/-- Omission passes the zero-positional binder. An explicit positional value
fails arity checking before the default store. -/
theorem keywordDefault_bind {layout : Core.Closure.Layout}
    (before : Core.Closure.Heap × Core.Closure.Frame layout)
    (value : Core.Closure.Value) (rest : List Core.Closure.Value) :
    Core.Closure.Call.bindPositional ⟨[], .nil⟩ [] before = .ok before ∧
      Core.Closure.Call.bindPositional ⟨[], .nil⟩ (value :: rest) before =
        .error (.defined (.positionalArity 0 (rest.length + 1))) := ⟨rfl, rfl⟩

/-- Installing the saved literal changes only its frame local. -/
theorem advance_keywordDefault {layout : Core.Closure.Layout} (table : Core.Closure.Executor.CodeTable)
    (globals : Core.Closure.Executor.GlobalLookup) (heap : Core.Closure.Heap)
    (frame : Core.Closure.Frame layout) (slot : Fin layout.locals) (value : Int)
    (body : Core.Closure.Executor.Body layout) (stack : Core.Closure.Executor.Stack) :
    Core.Closure.Executor.advanceIn table globals
        (.running heap frame (.store (.local slot) (.literal (.int value)) body) stack) =
      some (none, .running heap
        { frame with locals := fun query => if query = slot then some (.int value) else frame.locals query }
        body stack) := rfl

theorem constructMembership_raised {scope : Source.Scope} (key : Core.Text) (negated : Bool)
    (message : Option Core.Text) (rest : List (Instruction scope)) (session : Core.Module.Functions.Session)
    (error : Core.Closure.RuntimeError) :
    settleChainedAssertion (.instanceMembership key negated message) rest ⟨.raised error, session⟩ =
      .finished session (.raised error) := rfl

theorem constructMembership_returned {scope : Source.Scope} (key : Core.Text) (negated : Bool)
    (message : Option Core.Text) (rest : List (Instruction scope)) (session : Core.Module.Functions.Session)
    (receiver : Core.Closure.Value) :
    settleChainedAssertion (.instanceMembership key negated message) rest ⟨.returned receiver, session⟩ =
      settleMembership session rest (ProxyMembership.runInstance session.heap receiver key negated message) := rfl

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
