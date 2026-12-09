module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.TupleChain.Eval.Defs

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Run.Defs
public import Silmaril.Languages.Python.Compile.Closure.Run.Defs
public import Silmaril.Languages.Python.Compile.Closure.VarNames.Defs
public import Silmaril.Languages.Python.Core.Module.Functions.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.SelectedCallback.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.KeywordSpread.Defs

/-! # Run lowered module bindings and calls -/

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run

open Source (Scope)
open Compile.Closure (frameLayout)
open Core.Closure (CodeRef Frame Heap Layout RuntimeError Slot Value)
open Core.Closure.Executor (Body CodeTable Event)
open Core.Module.Functions (Invocation Session TopFunction)

structure Attribute where
  receiver : DictionaryInput
  field : String

def Attribute.lower {layout : Layout} (read : Attribute) : Core.Closure.Executor.Operand layout :=
  match read.receiver with
  | .global name => .readAttribute (.global name) read.field
  | .display entries => .readReceiverAttribute (.dictionaryDisplay entries) read.field

def Attribute.prepareIn (heap : Heap) (globals : Core.Closure.Executor.GlobalLookup) (read : Attribute) :
    EStateM.Result Core.Closure.Failure Heap Value :=
  read.lower.prepareIn globals heap (layout := ⟨0, 0, 0⟩) ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩

def readGlobalAttribute (heap : Heap) (globals : Core.Closure.Executor.GlobalLookup) (receiver field : String) :
    Except Core.Closure.Failure Value :=
  Core.Closure.Executor.preparationResult (Attribute.prepareIn heap globals ⟨.global receiver, field⟩)

def Attribute.name (read : Attribute) : String :=
  let receiver := match read.receiver with
    | .global name => name
    | .display _ => "dict"
  receiver ++ "." ++ read.field

def lowerAttribute {scope : Scope} (read : AttributeRead scope) : Attribute :=
  let receiver := match read.receiver with
    | .global name _ => DictionaryInput.global name
    | .display _ entries _ => DictionaryInput.display entries
  ⟨receiver, read.field⟩

inductive SetSide where
  | display (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem))
  | scalar (operand : Core.Module.Functions.Operand)
  | call (name : String) (arguments : List Core.Module.Functions.Operand)
  | attributeCall (read : Attribute) (arguments : List Core.Module.Functions.Operand)

inductive Argument where
  | iterRange (inputs : List Int)
  | iterListDisplay (items : List Core.Closure.GlobalTupleItem)
  | iterTuple (items : List Core.Module.TupleDispatch.Element)
  | iterText (value : Core.Text)
  | dictionaryKeysList (receiver : String)
  | explicitRangeList (inputs : List Int)
  | explicitRangeListStop (stop : String)
  | callRangeStop (callee stop following : String)
  | scalar (operand : Core.Module.Functions.Operand)
  | reciprocalDyadic (value : Silmaril.Numeric.Ieee754.F64.Finite)
  | dictionaryGet (test : Core.Module.Dictionary.Get)
  | dictionaryDisplay (entries : List Core.Module.Dictionary.Entry)
  | flatListDisplay (items : List Core.Closure.GlobalTupleItem)
  | listIntIndex (receiver : String) (index : Int)
  | setAlgebra (operator : SetOperator) (left right : SetSide)
  | setDisplay (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem))
  | updateSequence (value : Core.Module.Dictionary.UpdateSequence Core.Closure.GlobalTupleItem)
  | argumentTuple (items : List Core.Closure.GlobalTupleItem)
  | dictionaryMembership (negated : Bool) (key receiver : Core.Module.Functions.Operand)
  | dictionaryNot (operand : DictionaryInput)
  | callDictionary (name : String) (entries : List Core.Module.Dictionary.Entry)
  | call (name : String) (arguments : List Core.Module.Functions.Operand)
  | nullaryInteger (plan : NullaryIntegerActual.Plan)
  | chainedNullary (factory : String)
  | callIndex (name : String) (argument key : Core.Module.Functions.Operand)
  | attribute (read : Attribute)
  | attributeCall (read : Attribute) (arguments : List Core.Module.Functions.Operand)
  | callAttribute (name : String) (read : Attribute) (arguments : List Core.Module.Functions.Operand)

def nestedExpectedItem? : Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem →
    Option Core.Module.TupleDispatch.Element
  | .element (.literal (.int n)) => some (.int n)
  | .sequence .tuple items =>
    (items.mapM fun (item : Core.Closure.GlobalTupleItem) => match item with
      | .literal (.int n) => some n
      | _ => none).map (.intTuple none)
  | _ => none

/-- Only the discarded named call with a closed exact-integer expectation.
The nested form uses the existing source-order sequence-display plan. -/
def SelectedTupleEquality.Site.check? (destination : Core.Module.Functions.Destination)
    (outer : String) : List Argument → Option SelectedTupleEquality.Site
  | [.call inner operands, .argumentTuple items] => do
    let .discard := destination | none
    let actuals ← operands.mapM fun | .literal (.int n) => some n | _ => none
    let expected ← items.mapM fun | .literal (.int n) => some n | _ => none
    if actuals.length ≤ 3 ∧ 0 < expected.length ∧ expected.length ≤ 3 then
      some ⟨outer, inner, actuals, expected, none, none⟩
    else none
  | [.call inner operands, .updateSequence ⟨.tuple, items⟩] => do
    let .discard := destination | none
    let actuals ← operands.mapM fun | .literal (.int n) => some n | _ => none
    let expected ← items.mapM nestedExpectedItem?
    if decide (actuals.length ≤ 4) && Core.Closure.TupleEquality.nestedLiteralProfile expected then
      some ⟨outer, inner, actuals, [], some expected, none⟩
    else none
  | _ => none

inductive SequenceInput where
  | global (name : String)
  | list (items : List Core.Closure.GlobalTupleItem)
  | nestedList (items : List (Core.Closure.ListDisplayItem Core.Closure.GlobalTupleItem))
  | tuple (items : List Core.Closure.GlobalTupleItem)

def SequenceInput.lower {layout : Layout} : SequenceInput → Core.Closure.Executor.Operand layout
  | .global name => .readGlobal name
  | .list items => .flatListDisplay (items.map Core.Closure.GlobalTupleItem.lower)
  | .nestedList items => .nestedListDisplay (items.map (Core.Closure.ListDisplayItem.map Core.Closure.GlobalTupleItem.lower))
  | .tuple items => .tuple (items.map Core.Closure.GlobalTupleItem.lower)

abbrev ModuleOperand := Core.Closure.Executor.Operand ⟨0, 0, 0⟩

structure ModuleEvaluation where
  destination : Core.Module.Functions.Destination
  operand : ModuleOperand

structure SequenceIndex where
  receiver : SequenceInput
  index : Core.Module.Functions.Operand

def SequenceIndex.lower {layout : Layout} (read : SequenceIndex) : Core.Closure.Executor.Operand layout :=
  .sequenceIndex read.receiver.lower read.index.lower

abbrev CallAssertionPlan := CallAssertion.Plan Argument Core.Module.Functions.Operand

abbrev LocalImportBody := Body ⟨1, 0, 0⟩

inductive TryStep (scope : Scope) where
  | localImport (body : LocalImportBody)
  | plain (step : ExceptionalTry.Step scope)
  | augment (update : TupleFor.Update scope)
  | guarded (test : TupleFor.Test scope) (step : TryStep scope)
  | assertContext (test : ExceptionalTry.ContextTest scope)
  | sequenceRead (destination : Core.Module.Functions.Destination) (read : SequenceIndex)
  | evaluateList (action : ModuleEvaluation)
  | itemMutation (operation : ItemMutation Argument)
  | sequenceUnpack (plan : SequenceUnpack Argument)
  | textAssertion (plan : TextAssertion.Plan)
  | enter (plan : ExceptionalTry.Plan (TryStep scope))
  | reraise
  | assertCall (plan : CallAssertionPlan)
  | starredDiscard (callee : String) (input : Sum String Core.Module.Value)
  | keywordDiscard (callee keyword : String) (input : Sum String Int)
  | flat (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Core.Module.Functions.Operand)
  | nested (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument)

inductive Completion where
  | normal
  | raised (error : RuntimeError)
  | assertionError
  | codeFault (error : Core.Closure.Dispatch.Failure)
  | executorFault (error : Core.Closure.Executor.Fault)
  | scalarProfile
  | unprofiledVarNames (ref : CodeRef)
  | unsupportedVarNamesReceiver
  | codeMetadataFault (error : Core.Closure.Executor.MetadataFailure)
  deriving DecidableEq, Repr

def Completion.isPythonError : Completion → Bool
  | .raised _ | .assertionError => true
  | _ => false

inductive Instruction (scope : Scope) where
  | classBody (body : ModuleClass.Code)
  | classCellBody (body : ClassCell.Build)
  | classSuiteInstance (plan : ClassSuiteInstance.Plan)
  | descriptorStore (plan : LinkedDescriptor.Store)
  | descriptorSet (plan : LinkedDescriptor.Set) (allowPlain : Bool)
  | classFieldStore (plan : LinkedDescriptor.ClassFieldStore)
  | descriptorFieldComparison (plan : LinkedDescriptor.FieldComparison)
  | descriptorAssertRead (plan : LinkedDescriptor.AssertRead)
  | callClassCell (site : ClassCell.Site scope)
  | methodFreevars (test : MethodFreevars.Test scope)
  | functionAttributeStore (plan : FunctionAttributeStore.Plan scope)
  | preparedClass (plan : Core.Closure.Executor.ClassStatement.Plan)
  | localImport (body : LocalImportBody)
  | scalar (action : ModuleEntry.Action scope)
  | tupleFor (progress : TupleFor.Progress scope Completion)
  | liveModuleLoop (body : Body ⟨1, 0, 0⟩)
  | augAssign (name : String) (operator : Core.Closure.IntegerAugment) (right : Argument) (trackTuple : Bool := false)
  | exceptionalTry (plan : ExceptionalTry.Plan (ExceptionalTry.Step scope))
  | truthRaise (plan : TruthRaise.Plan scope)
  | proxyMembership (test : ProxyMembership.Test scope)
  | ownMembership (test : ProxyMembership.OwnTest scope)
  | constructMembership (test : ProxyMembership.OwnTest scope)
  | linkedOrder (plan : LinkedOrder.Plan scope)
  | linkedIndex (plan : LinkedIndex.Plan scope)
  | functionModule (plan : FunctionModule.Plan scope)
  | checkDoc (plan : LiteralDoc.Plan)
  | publishDoc (name : String) (function : TopFunction) (doc : Core.Text)
  | deleteGlobal (name : String)
  | bindLiveName (destination source : String)
  | publishFunctionModule (name : String) (function : TopFunction)
  | decorateFunctionModule (name : String) (target : TopFunction) (decorators : List DecoratedDefinition.Operand)
  | callModuleResult (destination callee : String)
  | tryCalls (plan : ExceptionalTry.Plan (TryStep scope))
  | assertCall (plan : CallAssertionPlan)
  | assertChainedMessage (test : CallAssertionPlan) (message : String)
  | assertStarredListNone (callee spread : String)
  | assertPositionalNone (callee : String) (actuals : List Int)
  | bindText (name : String) (value : Core.Text)
  | bindIdentityGenerator (name stop : String)
  | assertIdentityList (plan : Core.Closure.Executor.IdentityList.Assertion)
  | callIdentityList (plan : Core.Closure.Executor.IdentityList.EqualityCall)
  | callKeywordCollector (consumer : KeywordCollector.Consumer) (fn : TopFunction)
      (inputs : List (String × Core.Module.Dictionary.Argument))
  | assertImmediateLambda (fn : TopFunction) (arguments : List Core.Module.Functions.Operand)
      (expected : Core.Module.Functions.Operand)
  | readInlineFunctionActual (site : InlineFunctionActual.Site) (fn : TopFunction)
  | callFixedKeywordCollector (site : FixedKeywordCollector.CallSite)
  | checkMappingTupleIndex (site : FixedKeywordCollector.Indexed)
  | bindDictionary (name : String) (display : List Core.Module.Dictionary.Entry)
  | bindComputedDictionary (name : String) (items : List Argument)
  | readDictionary (name : String) (test : Core.Module.Dictionary.Get)
  | clearDictionary (destination : Option String) (call : Core.Module.Dictionary.Clear)
  | itemMutation (operation : ItemMutation Argument)
  | sequenceUnpack (plan : SequenceUnpack Argument)
  | textAssertion (plan : TextAssertion.Plan)
  | sequenceRead (destination : Core.Module.Functions.Destination) (read : SequenceIndex)
  | evaluateList (action : ModuleEvaluation)
  | starredResidual (plan : StarredResidual.Plan)
  | bindTuple (name : String) (items : List Core.Closure.GlobalTupleItem) (trackClosed : Bool := false)
  | assertNot (condition : Operand scope)
  | assertIntegerBuiltin (test : IntegerBuiltinTest scope)
  | assertBoolIdentity (test : BoolIdentityTest scope)
  | assertListConstruction (test : ListConstructionTest scope)
  | assertTupleChain (test : TupleChainTest scope)
  | textSliceGuard (test : TextSlice.Guard)
  | listIdentityGuard (guard : ListIdentity.Guard scope)
  | keywordTuple (site : SelectedTupleEquality.Site)
  | assertVarNames (receiver : String) (needle : List UInt32)
  | assertCodeMetadata (field : CodeMetadata) (receiver : String) (needle : List UInt32)
  | decorate (name : String) (target : TopFunction) (decorators : List DecoratedDefinition.Operand)
  | publish (name : String) (function : TopFunction)
  | publishOwnAttributes (name : String) (function : TopFunction)
  | publishGenerator (name : String) (definition : Generator.Program)
  | publishKeywordCollector (name : String) (function : TopFunction)
  | call (destination : Core.Module.Functions.Destination) (name : String) (operands : List Core.Module.Functions.Operand)
  | callLivePair (destination : Core.Module.Functions.Destination) (name left right : String)
  | callLiveFields (destination : Core.Module.Functions.Destination) (name : String)
      (actuals : List LinkedDescriptor.LiveActual)
  | callTupleIdentity (destination : Core.Module.Functions.Destination) (name : String) (test : TupleIdentity.Test)
  | callTupleFromListDisplay (destination : Core.Module.Functions.Destination) (contents : List Core.Module.Value)
      (outer : Option (String × List Argument))
  | callListDisplay (destination : Core.Module.Functions.Destination) (name : String)
      (display : ListDisplay.Display)
  /-- The source plan places this call immediately after the matching publication. -/
  | adjacentKeywordDiscard (name : String) (value : Int)
  | nestedCall (destination : Core.Module.Functions.Destination) (name : String) (arguments : List Argument)
  | chainedCall (destination : Core.Module.Functions.Destination) (factory : String)
      (inputs : List Core.Module.Functions.Operand) (arguments : List Argument)
  | bindSetAlgebra (name : String) (operator : SetOperator) (left right : SetSide)
  | bindAttribute (name : String) (read : Attribute)
  | bindClosure (destination receiver : String) (call : Bool)
      (projection : Option (Core.Module.Functions.Operand × Bool))
  | attributeCall (destination : Core.Module.Functions.Destination) (read : Attribute) (arguments : List Argument)
  | classMethodChain (read : Attribute) (arguments : List Argument)

abbrev Instruction.assertSequenceLength {scope : Scope} (test : SequenceLengthTest scope) : Instruction scope :=
  .assertIntegerBuiltin test.toIntegerBuiltin

inductive CompileError where
  | source (error : Functions.Error)
  | incomingCaptures (path : Source.BlockPath)
  | functionBody (error : Compile.Closure.Run.Error)
  | callOperand
  | localModulesRequired
  | localImportProfile
  deriving Repr

def callOperand? {scope : Scope} : Operand scope → Option Core.Module.Functions.Operand
  | .integer value => some (.literal (.int value))
  | .boolean value => some (.literal (.bool value))
  | .read name _ => some (.readGlobal name)
  | .binary .equal (.boolean left) (.boolean right) => some (.literal (.bool (left == right)))
  | .none_ | .binary .. | .identityChain .. => none

def callValue? {scope : Scope} : CallValue scope → Option Core.Module.Functions.Operand
  | .scalar operand => callOperand? operand
  | .intDivMod op numerator divisor => some (.intDivMod op numerator divisor)
  | .intTrueDiv numerator divisor => some (.intTrueDiv numerator divisor)
  | .floatDivMod op operands => some (.floatDivMod op operands)
  | .floatDiv operands => some (.floatDiv operands)
  | .mixedAdd integer floating => some (.mixedAdd integer floating)
  | .floatAdd left right => some (.floatAdd left right)
  | .floatSub operands => some (.floatSub operands)
  | .floatMul operands => some (.floatMul operands)
  | .float64 value => some (.literal (.float64 value))
  | .reciprocalDyadic _ => none
  | .tuple items => some (.tuple items)
  | .text value => some (.literal (.text value))
  | .textSlice receiver bounds => some (.textSlice receiver bounds)

def immediateScalarOperand? {scope : Scope} (source : CallValue scope) : Option Core.Module.Functions.Operand := do
  if let .scalar .none_ := source then return .literal .none
  let operand ← callValue? source
  match operand with
  | .literal (.int _) | .literal (.bool _) | .literal (.text _) | .readGlobal _ | .intDivMod .. => some operand
  | _ => none

def lowerSetSide {scope : Scope} : SetOperand scope → Option SetSide
  | .display items => some (.display items)
  | .value (.scalar .none_) => some (.scalar (.literal .none))
  | .value operand => (callValue? operand).map .scalar
  | .call name _ operands => (operands.mapM callValue?).map (.call name)
  | .attributeCall read operands => (operands.mapM callValue?).map (.attributeCall (lowerAttribute read))

def callArgument? {scope : Scope} : CallArgument scope → Option Argument
  | .dictionaryGet test => some (.dictionaryGet test)
  | .dictionaryDisplay entries => some (.dictionaryDisplay entries)
  | .flatListDisplay items => some (.flatListDisplay items)
  | .iterRange inputs => some (.iterRange inputs)
  | .iterListDisplay items => some (.iterListDisplay items)
  | .iterTuple items => some (.iterTuple items)
  | .iterText value => some (.iterText value)
  | .dictionaryKeysList receiver => some (.dictionaryKeysList receiver)
  | .explicitRangeList inputs => some (.explicitRangeList inputs)
  | .explicitRangeListStop stop => some (.explicitRangeListStop stop)
  | .callRangeStop callee stop following => some (.callRangeStop callee stop following)
  | .listIntIndex name _ index => some (.listIntIndex name index)
  | .setAlgebra op left right => return .setAlgebra op (← lowerSetSide left) (← lowerSetSide right)
  | .setDisplay items => some (.setDisplay items)
  | .updateSequence value => some (.updateSequence value)
  | .dictionaryNot operand => some (.dictionaryNot operand)
  | .callDictionary name _ entries => some (.callDictionary name entries)
  | .dictionaryMembership negated key receiver => do
    let first ← match key with
      | .scalar .none_ => some (.literal .none)
      | _ => callValue? key
    let second ← callValue? receiver
    return .dictionaryMembership negated first second
  | .value (.scalar .none_) => some (.scalar (.literal .none))
  | .value (.tuple items) => some (.argumentTuple items)
  | .value operand => (callValue? operand).map .scalar
  | .call name _ operands => (operands.mapM callValue?).map (.call name)
  | .nullaryInteger plan _ => some (.nullaryInteger plan)
  | .chainedNullary factory _ => some (.chainedNullary factory)
  | .callIndex name _ argument key => return .callIndex name (← callValue? argument) (← callValue? key)
  | .attribute read => some (.attribute (lowerAttribute read))
  | .attributeCall read operands => (operands.mapM callValue?).map (.attributeCall (lowerAttribute read))
  | .callAttribute name _ read operands =>
    (operands.mapM callValue?).map (.callAttribute name (lowerAttribute read))

def Argument.isNullaryInteger : Argument → Bool
  | .nullaryInteger _ => true
  | _ => false

def Argument.isIteratorArgument : Argument → Bool
  | .iterRange _ | .iterListDisplay _ | .iterTuple _ | .iterText _ | .dictionaryKeysList _ => true
  | _ => false

def Argument.isRangeArgument : Argument → Bool
  | .explicitRangeList _ | .explicitRangeListStop _ | .callRangeStop .. | .iterRange _ | .iterListDisplay _ | .iterTuple _ | .iterText _ | .dictionaryKeysList _ => true
  | _ => false

def Argument.isReciprocal : Argument → Bool
  | .reciprocalDyadic _ => true
  | _ => false

def Argument.reciprocalCompanion : Argument → Bool
  | .reciprocalDyadic _ | .scalar (.literal (.int _)) | .scalar (.literal (.float64 _))
  | .scalar (.readGlobal _) => true
  | _ => false

/-- Preserve the reciprocal marker only on a direct named call with scalar
numeric operands. The captured runner uses it to select the namespace before
visiting those operands. Other call forms do not gain this literal profile. -/
def lowerNestedArguments {scope : Scope} (operands : List (CallArgument scope)) : Option (List Argument) := do
  let arguments ← operands.mapM fun
    | .value (.reciprocalDyadic value) => some (.reciprocalDyadic value)
    | arg => callArgument? arg
  if arguments.any Argument.isReciprocal && !arguments.all Argument.reciprocalCompanion then none
  else some arguments

def destination {scope : Scope} : Functions.Destination scope → Core.Module.Functions.Destination
  | .discard => .discard
  | .store name _ => .bindGlobal name
  | .assertion => .assert

def lowerCallAssertion {scope : Scope}
    (plan : CallAssertion.Plan (CallArgument scope) (CallValue scope)) : Option CallAssertionPlan := do
  let call ← callArgument? plan.call
  let test ← match plan.test with
    | .equal (.scalar .none_) => some (.equal (.literal .none))
    | .equal operand => (callValue? operand).map CallAssertion.Test.equal
    | .classIs name => some (.classIs name)
    | .dictionaryEqual operand => (callArgument? operand).map CallAssertion.Test.dictionaryEqual
    | .andBoolean value => some (.andBoolean value)
  return ⟨call, test⟩

def lowerSequenceInput {scope : Scope} : SequenceReceiver scope → SequenceInput
  | .global name _ => .global name
  | .list items => .list items
  | .nestedList items => .nestedList items
  | .tuple items => .tuple items

def listOperand? {scope : Scope} : CallValue scope → Option Core.Module.Functions.Operand
  | .scalar .none_ => some (.literal .none)
  | value => callValue? value

def lowerSequenceIndex {scope : Scope} (read : SequenceRead scope) : Option SequenceIndex := do
  return ⟨lowerSequenceInput read.receiver, ← listOperand? read.index⟩

def lowerFlatListAction {scope : Scope} : FlatListAction scope → Option ModuleEvaluation
  | .bind name _ display => some ⟨.bindGlobal name, (lowerSequenceInput display).lower⟩
  | .bindRange name _ inputs => some ⟨.bindGlobal name, .explicitRangeList inputs⟩
  | .equal left right => some ⟨.assert, .flatListEqual (lowerSequenceInput left).lower (lowerSequenceInput right).lower⟩
  | .call target method receiver _ argument => do
    let operand ← match argument with
      | .value value => (listOperand? value).map Core.Module.Functions.Operand.lower
      | .display display => some (lowerSequenceInput display).lower
    return ⟨destination target, .flatListCall method (.readGlobal receiver) operand⟩

def localModuleOperand (manifest : LocalModules.Manifest) (path : List String) (bindLeaf : Bool) :
    Core.Closure.Executor.Operand ⟨1, 0, 0⟩ :=
  match path with
  | [parent, child] =>
    let fullName := parent ++ "." ++ child
    .localModuleRead (.resolveChild
      ⟨parent, fullName, (manifest.entry? parent).map (fun entry => (entry.value, entry.package)),
        manifest.resolve fullName⟩ bindLeaf)
  | _ =>
    let name := String.intercalate "." path
    match manifest.cold with
    | some plan =>
      if plan.parentName == name then .localModuleRead (.resolveCold plan)
      else .localModuleRead (.resolve name none)
    | none => .localModuleRead (.resolve name (manifest.resolve name))

def lowerLocalImport (manifest : Option LocalModules.Manifest)
    (statement : LocalModules.Statement) : Except CompileError LocalImportBody := do
  let some manifest := manifest | throw .localModulesRequired
  let saved : Slot ⟨1, 0, 0⟩ := .local 0
  let resolve := localModuleOperand manifest
  let read (ref : LocalModules.Reference) : Core.Closure.Executor.LocalModulePath ⟨1, 0, 0⟩ :=
    ⟨.global ref.receiver, ref.fields⟩
  let finish : LocalImportBody := .ret (.literal .none)
  let bind (member name : String) (fromImport : Bool) (next : LocalImportBody) :=
    Body.storeGlobal name (.localModuleRead (.member (.slot saved) member fromImport)) next
  let underColdParent (path : List String) := manifest.cold.any fun plan => path.head? == some plan.parentName
  match statement with
  | .importModule path bound leaf =>
    if path.length != 1 && underColdParent path then throw .localImportProfile
    if manifest.stock.isSome && (path.length != 1 || (manifest.resolve (String.intercalate "." path)).isNone) then
      throw .localImportProfile
    return .storeGlobal bound (resolve path leaf) finish
  | .importMembers path bindings =>
    if manifest.stock.isSome || underColdParent path || ((manifest.entry? (String.intercalate "." path)).any (·.package)) then
      throw .localImportProfile
    let stores := bindings.foldr
      (fun binding next => bind binding.member (binding.alias.getD binding.member) true next) finish
    return .store saved (resolve path true) stores
  | .importStar path =>
    if manifest.stock.isSome || underColdParent path then throw .localImportProfile
    let names ← match manifest.entry? (String.intercalate "." path) with
      | none => pure []
      | some entry => entry.all.elim (.error .localImportProfile) .ok
    return .store saved (resolve path true) (names.foldr (fun name => bind name name false) finish)
  | .assertMember ref expected =>
    return .assert (.stockEquality false (.localModuleRead (.path (read ref)))
      (.literal (Value.ofTupleElement expected))) finish
  | .assertIdentity left right negated =>
    return .assert (.localModuleRead (.identity (read left) (read right) negated)) finish
  | .discardName name => return .ret (.readGlobal name)

def lowerTryStep {scope : Scope} (manifest : Option LocalModules.Manifest) : ExceptionalTry.CallStep scope → Except CompileError (TryStep scope)
  | .localImport statement => (lowerLocalImport manifest statement).map .localImport
  | .plain step => .ok (.plain step)
  | .augment update => .ok (.augment update)
  | .assertContext test => .ok (.assertContext test)
  | .sequenceRead target read =>
    (lowerSequenceIndex read).elim (.error .callOperand) fun code =>
      .ok (.sequenceRead (destination target) code)
  | .flatList action =>
    (lowerFlatListAction action).elim (.error .callOperand) (fun code => .ok (.evaluateList code))
  | .textAssertion plan => .ok (.textAssertion plan)
  | .sequenceUnpack plan => do
    let some source := callArgument? plan.source | throw .callOperand
    return .sequenceUnpack ⟨plan.names, source⟩
  | .itemMutation operation => do
    let some checked := operation.mapM callArgument? | throw .callOperand
    return .itemMutation checked
  | .reraise => .ok .reraise
  | .assertCall plan => (lowerCallAssertion plan).elim (.error .callOperand) (fun code => .ok (.assertCall code))
  | .starredDiscard plan => .ok (.starredDiscard plan.callee (plan.input.map (·.1) id))
  | .keywordDiscard plan => .ok (.keywordDiscard plan.callee plan.keyword (plan.input.map (·.1) id))
  | .flat target name _ operands =>
    (operands.mapM callOperand?).elim (.error .callOperand) fun arguments =>
      .ok (.flat (destination target) name arguments)
  | .nested target name _ operands =>
    (operands.mapM callArgument?).elim (.error .callOperand) fun arguments =>
      .ok (.nested (destination target) name arguments)

def lowerProtectedStep {scope : Scope} (manifest : Option LocalModules.Manifest) : ExceptionalTry.ProtectedStep scope → Except CompileError (TryStep scope)
  | .leaf step => lowerTryStep manifest step
  | .enter plan => (plan.mapM (lowerTryStep manifest)).map .enter
  | .guarded test step => (lowerTryStep manifest step).map (.guarded test)

/-- The literal belongs to the function's linked entry. The zero-positional
binder must succeed before this store initializes the keyword-only local. -/
def initializeKeywordDefault {layout : Layout} (code : Compile.Closure.Body.Code layout) :
    Option (Fin layout.locals × Int) → Compile.Closure.Body.Code layout
  | none => code
  | some (slot, value) => .assign (.local slot) (.integer value) code

def linkHooks (tree : Source.ScopeTree) (first : Nat) : List ModuleClass.HookBody →
    List (Core.Closure.Class.HookStep ModuleClass.layout) × List Compile.Closure.Link.Block
  | [] => ([], [])
  | hook :: rest =>
    let linked := Compile.Closure.Link.linkBody (first + 1) tree hook.body
    let entry : Core.Closure.Dispatch.Entry Compile.Closure.Link.Code :=
      ⟨hook.frameLayout, { parameters := hook.formals, body := linked.code }⟩
    let block : Compile.Closure.Link.Block := ⟨hook.path, entry⟩
    let (tail, blocks) := linkHooks tree (first + 1 + linked.children.length) rest
    (⟨hook.kind, ⟨first, hook.frameLayout⟩, hook.keywordCollector, hook.after, hook.keywordFormals,
        hook.intSubclass, hook.metaclass⟩ :: tail,
      ((block.withFreeVars tree).withCellVars tree).withCodeNames tree :: (linked.children ++ blocks))

def lowerInstructions {scope : Scope} (tree : Source.ScopeTree) (next : Nat) (actions : List (Functions.Action scope))
    (manifest : Option LocalModules.Manifest := none) :
    Except CompileError (List (Instruction scope) × List Compile.Closure.Link.Block) :=
  match actions with
  | [] => .ok ([], [])
  | .methodClassBody (.hooks source) :: rest => do
    let (hooks, entries) := linkHooks tree next source.hooks
    let plan : Core.Closure.Class.Plan ModuleClass.layout (Core.Closure.Executor.Operand ModuleClass.layout) :=
      ⟨source.name, [.single source.base], source.before, none, none, none, hooks⟩
    let body : ModuleClass.Code := .defineClass (.local 0) plan
      (.storeGlobal source.name (.read (.local 0)) (.ret (.literal .none)))
    let (instructions, blocks) ← lowerInstructions tree (next + entries.length) rest manifest
    return (.classBody body :: instructions, entries ++ blocks)
  | .methodClassBody (.lexicalCell source) :: rest => do
    let linked := Compile.Closure.Link.linkBody (next + 1) tree source.body
    let entry : Core.Closure.Dispatch.Entry Compile.Closure.Link.Code :=
      ⟨source.methodLayout, { parameters := source.formals, body := linked.code }⟩
    let block : Compile.Closure.Link.Block := ⟨source.path, entry⟩
    let method : Core.Closure.Class.Method ClassCell.layout :=
      ⟨source.method, ⟨next, source.methodLayout⟩, fun _ => .owned 0⟩
    let (instructions, blocks) ← lowerInstructions tree (next + 1 + linked.children.length) rest manifest
    let methodBlock := MethodFreevars.attach tree ((block.withCellVars tree).withCodeNames tree)
    return (.classCellBody ⟨source.name, source.fields, method, source.captures⟩ :: instructions,
      methodBlock :: (linked.children ++ blocks))
  | .methodClassBody (.ordinary body) :: rest => do
    let linked := Compile.Closure.Link.linkBody next tree body
    let some lowered := Compile.Closure.Run.lowerCode linked.code
      | throw (.functionBody (.bodyProfile tree.scope.context.path))
    let (instructions, blocks) ← lowerInstructions tree (next + linked.children.length) rest manifest
    let children := match body with
      | .defineClassMethod _ _ _ name .. =>
        if Core.Closure.Class.ownedScalarName name then linked.children.map (MethodFreevars.attach tree)
        else linked.children
      | _ => linked.children
    return (.classBody lowered.val :: instructions, children ++ blocks)
  | .descriptorStore plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.descriptorStore plan :: instructions, blocks)
  | .descriptorSet plan allowPlain :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.descriptorSet plan allowPlain :: instructions, blocks)
  | .classFieldStore plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.classFieldStore plan :: instructions, blocks)
  | .descriptorFieldComparison plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.descriptorFieldComparison plan :: instructions, blocks)
  | .descriptorAssertRead plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.descriptorAssertRead plan :: instructions, blocks)
  | .classSuiteInstance plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.classSuiteInstance plan :: instructions, blocks)
  | .classBody body :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.classBody body :: instructions, blocks)
  | .callClassCell site :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callClassCell site :: instructions, blocks)
  | .methodFreevars test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.methodFreevars test :: instructions, blocks)
  | .functionAttributeStore plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.functionAttributeStore plan :: instructions, blocks)
  | .preparedClass plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.preparedClass plan :: instructions, blocks)
  | .localImport statement :: rest => do
    let body ← lowerLocalImport manifest statement
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.localImport body :: instructions, blocks)
  | .scalar action :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.scalar action :: instructions, blocks)
  | .appendEach target source receiver :: rest => do
    let slot : Slot ⟨1, 0, 0⟩ := .local 0
    let actions : List (Core.Closure.Try.Finally.Step ⟨1, 0, 0⟩ (Core.Closure.Executor.Operand ⟨1, 0, 0⟩)) :=
      [.each slot (.readGlobal source) false
        [.storeGlobal target (.read slot), .action (.discard (.flatListCall .append (.readGlobal receiver) (.read slot)))] []]
    let body := Body.tryFinally (.inBody actions []) (.ret (.literal .none))
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.liveModuleLoop body :: instructions, blocks)
  | .rangeDictionaryStore target receiver inputs value :: rest => do
    let slot : Slot ⟨1, 0, 0⟩ := .local 0
    let actions : List (Core.Closure.Try.Finally.Step ⟨1, 0, 0⟩ (Core.Closure.Executor.Operand ⟨1, 0, 0⟩)) :=
      [.each slot (.read slot) false
        [.storeGlobal target (.read slot), .action (.discard (.storeDictionaryLoopItem receiver slot value))] []]
    let body := Body.call slot (.readGlobal "range") (inputs.map fun n => .literal (.int n))
      (.tryFinally (.inBody actions []) (.ret (.literal .none)))
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.liveModuleLoop body :: instructions, blocks)
  | .tupleFor code :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.tupleFor ⟨code, []⟩ :: instructions, blocks)
  | .augAssign name _ op right :: rest => do
    let some operand := callArgument? right | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.augAssign name op operand :: instructions, blocks)
  | .exceptionalTry plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.exceptionalTry plan :: instructions, blocks)
  | .truthRaise plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.truthRaise plan :: instructions, blocks)
  | .deleteGlobal name _ :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.deleteGlobal name :: instructions, blocks)
  | .moduleDoc value :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindText "__doc__" value :: instructions, blocks)
  | .checkDoc plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.checkDoc plan :: instructions, blocks)
  | .functionModule plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.functionModule plan :: instructions, blocks)
  | .proxyMembership test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.proxyMembership test :: instructions, blocks)
  | .ownMembership test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.ownMembership test :: instructions, blocks)
  | .constructMembership test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.constructMembership test :: instructions, blocks)
  | .linkedOrder plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.linkedOrder plan :: instructions, blocks)
  | .linkedIndex plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.linkedIndex plan :: instructions, blocks)
  | .tryCalls plan :: rest => do
    let lowered ← plan.mapM (lowerProtectedStep manifest)
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.tryCalls lowered :: instructions, blocks)
  | .bindIdentityGenerator name stop :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindIdentityGenerator name stop :: instructions, blocks)
  | .assertIdentityList plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest
    return (.assertIdentityList plan :: instructions, blocks)
  | .callIdentityList plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest
    return (.callIdentityList plan :: instructions, blocks)
  | .defineFixedKeywordCollector plan :: rest => do
    let layout := frameLayout plan.child.scope
    if captures : layout.captures = 0 then
      let linked : Compile.Closure.Link.LinkedBody layout := match plan.body with
        | .returnMembers members => ⟨.ret (if plan.signature.collectKeywords then .dictionaryTuple members
          else .freshTuple (members.map .read)), []⟩
        | .checkedBody body => Compile.Closure.Link.linkBody (next + 1) tree body
      let definition : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout := {
        parameters := plan.parameters, body := linked.code, keywordCollector := some plan.signature }
      let root : Compile.Closure.Link.Block := ⟨plan.child.scope.context.path, ⟨layout, definition⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + linked.children.length) rest manifest
      return (.publishKeywordCollector plan.signature.name ⟨⟨next, layout⟩, captures⟩ :: instructions,
        root :: (linked.children ++ blocks))
    else throw (.incomingCaptures plan.child.scope.context.path)
  | .callFixedKeywordCollector site :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callFixedKeywordCollector site :: instructions, blocks)
  | .checkMappingTupleIndex site :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.checkMappingTupleIndex site :: instructions, blocks)
  | .callKeywordCollector plan :: rest => do
    let layout := frameLayout plan.child.scope
    if captures : layout.captures = 0 then
      let nested := Compile.Closure.Link.linkBody (next + 1) tree plan.body
      let definition : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout :=
        { parameters := plan.parameters, body := nested.code }
      let root : Compile.Closure.Link.Block := ⟨plan.child.scope.context.path, ⟨layout, definition⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + nested.children.length) rest manifest
      return (.callKeywordCollector plan.consumer ⟨⟨next, layout⟩, captures⟩ plan.inputs :: instructions,
        root :: (nested.children ++ blocks))
    else throw (.incomingCaptures plan.child.scope.context.path)
  | .assertImmediateLambda plan :: rest => do
    let some arguments := plan.arguments.mapM immediateScalarOperand? | throw .callOperand
    let some expected := immediateScalarOperand? plan.expected | throw .callOperand
    let child := plan.definition.child
    let layout := frameLayout child.scope
    if captures : layout.captures = 0 then
      let nested := Compile.Closure.Link.linkBody (next + 1) tree (.ret plan.definition.result)
      let definition : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout :=
        { parameters := plan.definition.parameters, body := nested.code }
      let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨layout, definition⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + nested.children.length) rest manifest
      return (.assertImmediateLambda ⟨⟨next, layout⟩, captures⟩ arguments expected :: instructions,
        root :: (nested.children ++ blocks))
    else throw (.incomingCaptures child.scope.context.path)
  | .readInlineFunctionActual plan :: rest => do
    let child := plan.definition.child
    let layout := frameLayout child.scope
    if captures : layout.captures = 0 then
      let nested := Compile.Closure.Link.linkBody (next + 1) tree (.ret plan.definition.result)
      let definition : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout :=
        { parameters := plan.definition.parameters, body := nested.code }
      let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨layout, definition⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + nested.children.length) rest manifest
      return (.readInlineFunctionActual plan.site ⟨⟨next, layout⟩, captures⟩ :: instructions,
        root :: (nested.children ++ blocks))
    else throw (.incomingCaptures child.scope.context.path)
  | .bindText name _ value :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindText name value :: instructions, blocks)
  | .bindDictionary name _ display :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindDictionary name display :: instructions, blocks)
  | .bindComputedDictionary name _ items :: rest => do
    let some prepared := items.mapM callArgument? | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindComputedDictionary name prepared :: instructions, blocks)
  | .readDictionary name _ test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.readDictionary name test :: instructions, blocks)
  | .clearDictionary destination call :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.clearDictionary destination call :: instructions, blocks)
  | .starredResidual plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.starredResidual plan :: instructions, blocks)
  | .flatList action :: rest => do
    let some code := lowerFlatListAction action | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.evaluateList code :: instructions, blocks)
  | .sequenceRead target read :: rest => do
    let some code := lowerSequenceIndex read | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.sequenceRead (destination target) code :: instructions, blocks)
  | .textAssertion plan :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.textAssertion plan :: instructions, blocks)
  | .sequenceUnpack plan :: rest => do
    let some source := callArgument? plan.source | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.sequenceUnpack ⟨plan.names, source⟩ :: instructions, blocks)
  | .itemMutation operation :: rest => do
    let some checked := operation.mapM callArgument? | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.itemMutation checked :: instructions, blocks)
  | .bindTuple name _ items :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindTuple name items :: instructions, blocks)
  | .assertNot condition :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertNot condition :: instructions, blocks)
  | .assertCall plan :: rest => do
    let some checked := lowerCallAssertion plan | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertCall checked :: instructions, blocks)
  | .assertChainedMessage test message :: rest => do
    let some checked := lowerCallAssertion test | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertChainedMessage checked message :: instructions, blocks)
  | .assertStarredListNone test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertStarredListNone test.callee test.spread :: instructions, blocks)
  | .assertPositionalNone test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertPositionalNone test.callee test.actuals :: instructions, blocks)
  | .assertIntegerBuiltin test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertIntegerBuiltin test :: instructions, blocks)
  | .assertBoolIdentity test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertBoolIdentity test :: instructions, blocks)
  | .assertListConstruction test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertListConstruction test :: instructions, blocks)
  | .assertTupleChain test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertTupleChain test :: instructions, blocks)
  | .textSliceGuard test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.textSliceGuard test :: instructions, blocks)
  | .listIdentityGuard guard :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.listIdentityGuard guard :: instructions, blocks)
  | .keywordTuple code _ _ :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    let site : SelectedTupleEquality.Site := {
      outer := "___assertEqual", inner := code.inner, actuals := [], expected := code.expected,
      keywordActuals := some code.actuals }
    return (.keywordTuple site :: instructions, blocks)
  | .assertVarNames receiver _ needle :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertVarNames receiver needle :: instructions, blocks)
  | .assertCodeMetadata field receiver _ needle :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.assertCodeMetadata field receiver needle :: instructions, blocks)
  | .call target name _ operands :: rest => do
    let lowered : Option (List Core.Module.Functions.Operand) := match target, operands with
      | .store _ _, [.none_] => some [.literal .none]
      | _, _ => operands.mapM callOperand?
    let some arguments := lowered | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.call (destination target) name arguments :: instructions, blocks)
  | .callLivePair target name _ left right _ _ :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callLivePair (destination target) name left right :: instructions, blocks)
  | .callLiveFields target name _ actuals :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callLiveFields (destination target) name actuals :: instructions, blocks)
  | .callTupleIdentity target name _ test :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callTupleIdentity (destination target) name test :: instructions, blocks)
  | .callTupleFromListDisplay target name _ contents arguments :: rest => do
    let some outer := arguments.mapM (fun rest => (rest.mapM callArgument?).map (name, ·)) | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callTupleFromListDisplay (destination target) contents outer :: instructions, blocks)
  | .callListDisplay target name _ display :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.callListDisplay (destination target) name display :: instructions, blocks)
  | .adjacentKeywordDiscard name _ value :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.adjacentKeywordDiscard name value :: instructions, blocks)
  | .nestedCall target name _ operands :: rest => do
    let some arguments := lowerNestedArguments operands | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.nestedCall (destination target) name arguments :: instructions, blocks)
  | .chainedCall target factory _ inputs operands :: rest => do
    let some first := inputs.mapM callValue? | throw .callOperand
    let some arguments := operands.mapM callArgument? | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.chainedCall (destination target) factory first arguments :: instructions, blocks)
  | .bindSetAlgebra name _ op left right :: rest => do
    let some lhs := lowerSetSide left | throw .callOperand
    let some rhs := lowerSetSide right | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindSetAlgebra name op lhs rhs :: instructions, blocks)
  | .bindAttribute name _ read :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.bindAttribute name (lowerAttribute read) :: instructions, blocks)
  | .bindClosure name _ observation :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    let (receiver, projection) ← match observation with
      | .tuple receiver => pure (receiver, none)
      | .indexed receiver _ key _ exactClass => do
        let some operand := listOperand? key | throw .callOperand
        pure (receiver, some (operand, exactClass))
    return (.bindClosure name receiver.name (receiver.form != .name) projection :: instructions, blocks)
  | .attributeCall target read operands :: rest => do
    let some arguments := operands.mapM callArgument? | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.attributeCall (destination target) (lowerAttribute read) arguments :: instructions, blocks)
  | .classMethodChain read _ operands :: rest => do
    let some arguments := operands.mapM callArgument? | throw .callOperand
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.classMethodChain (lowerAttribute read) arguments :: instructions, blocks)
  | .defineGenerator name definition :: rest => do
    let (instructions, blocks) ← lowerInstructions tree next rest manifest
    return (.publishGenerator name definition :: instructions, blocks)
  | .decorate name _ child parameters code saved decorators :: rest => do
    let layout := frameLayout child.scope
    if captures : layout.captures = 0 then
      let linked := Compile.Closure.Link.linkBody (next + 1) tree code
      let entry : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout := {
        parameters, body := linked.code, savedPositionals := saved
        exactNullary := parameters.slots.isEmpty && saved.isNone }
      let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨layout, entry⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + linked.children.length) rest manifest
      return (.decorate name ⟨⟨next, layout⟩, captures⟩ decorators :: instructions,
        (((root.withFreeVars tree).withCellVars tree).withCodeNames tree) :: (linked.children ++ blocks))
    else throw (.incomingCaptures child.scope.context.path)
  | .defineDoc name child parameters code doc :: rest => do
    let layout := frameLayout child.scope
    if captures : layout.captures = 0 then
      let linked := Compile.Closure.Link.linkBody (next + 1) tree code
      let entry : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout := {
        parameters, body := linked.code, exactNullary := parameters.slots.isEmpty }
      let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨layout, entry⟩⟩
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + linked.children.length) rest manifest
      let target : TopFunction := ⟨⟨next, layout⟩, captures⟩
      let publish := doc.elim (.publish name target) (.publishDoc name target)
      return (publish :: instructions,
        (((root.withFreeVars tree).withCellVars tree).withCodeNames tree) :: (linked.children ++ blocks))
    else throw (.incomingCaptures child.scope.context.path)
  | .define name _ child parameters code keywordDefault collectPositionals savedPositionals fixedNames :: rest => do
    let layout := frameLayout child.scope
    if captures : layout.captures = 0 then
      let nested := Compile.Closure.Link.linkBody (next + 1) tree (initializeKeywordDefault code keywordDefault)
      let (instructions, blocks) ← lowerInstructions tree (next + 1 + nested.children.length) rest manifest
      let exactNullary := parameters.slots.isEmpty && keywordDefault.isNone && !collectPositionals && savedPositionals.isNone
      let definition : Core.Closure.Dispatch.Definition Compile.Closure.Link.Code layout := {
        parameters, body := nested.code, collectPositionals, savedPositionals, fixedNames, exactNullary }
      let root : Compile.Closure.Link.Block := ⟨child.scope.context.path, ⟨layout, definition⟩⟩
      let profiled := match keywordDefault with
        | none => ((root.withFreeVars tree).withCellVars tree).withCodeNames tree
        | some _ => root
      return (.publish name ⟨⟨next, layout⟩, captures⟩ :: instructions,
        profiled :: (nested.children ++ blocks))
    else throw (.incomingCaptures child.scope.context.path)

def Instruction.observesTupleIdentity {scope : Scope} : Instruction scope → Bool
  | .callTupleIdentity .. => true
  | _ => false

/-- Only modules observing tuple identity need a witness for closed
nonempty tuples. Bindings, aliases, and calls share the same carrier. -/
def retainTupleOrigins {scope : Scope} (instructions : List (Instruction scope)) : List (Instruction scope) :=
  if instructions.any Instruction.observesTupleIdentity then
    instructions.map fun
      | .bindTuple name items _ => .bindTuple name items true
      | .augAssign name op right _ => .augAssign name op right true
      | instruction => instruction
  else instructions

/-- Only this checked module profile needs identity-bearing function
metadata. Mark the selected definitions before execution, never at first read. -/
def retainFunctionModules {scope : Scope} (instructions : List (Instruction scope)) : List (Instruction scope) :=
  if instructions.any (fun | .functionModule _ => true | _ => false) then
    instructions.map fun
      | .publish name target => .publishFunctionModule name target
      | .decorate name target decorators => .decorateFunctionModule name target decorators
      | .call (.bindGlobal name) callee [] => .callModuleResult name callee
      | instruction => instruction
  else instructions

/-- In checked attribute-writing modules, ordinary definitions acquire
owned storage at publication. Aliases and invocations never allocate it. -/
def retainFunctionAttributes {scope : Scope} (instructions : List (Instruction scope)) : List (Instruction scope) :=
  if instructions.any (fun | .functionAttributeStore _ => true | _ => false) then
    instructions.map fun
      | .publish name target => .publishOwnAttributes name target
      | instruction => instruction
  else instructions

/-- Direct copies of a name this module can delete must use the live
module-plus-builtin resolver, not the flat seeded compatibility projection. -/
def retainDeletedNameReads {scope : Scope} (instructions : List (Instruction scope)) : List (Instruction scope) :=
  let deleted := instructions.filterMap fun | .deleteGlobal name => some name | _ => none
  instructions.map fun
    | instruction@(.scalar (.assign destination _ (.read source _))) =>
      if deleted.contains source then .bindLiveName destination source else instruction
    | instruction => instruction

structure Compiled (source : Source.Module) where
  checked : Functions.Checked source
  instructions : List (Instruction checked.tree.scope)
  linked : List Compile.Closure.Link.Block
  entries : List Compile.Closure.Run.ExecutorEntry
  lowered : Compile.Closure.Run.TableTranslation linked entries

def Compiled.table {source : Source.Module} (compiled : Compiled source) : CodeTable :=
  fun key => compiled.entries[key]?

/-- Recover an unbound-name diagnostic at the indicated failing code key.
Only linked ordinary function scopes with matching layouts participate. -/
def Compiled.unboundException? {source : Source.Module} (compiled : Compiled source)
    (key : Nat) (error : RuntimeError) : Option Core.Closure.ExceptionInstance := do
  let block ← compiled.linked[key]?
  let scope ← Compile.Closure.Link.blockScope? compiled.checked.tree block
  Compile.Closure.unboundException? scope.val error

def compileWithLocalModules (source : Source.Module) (manifest : Option LocalModules.Manifest) :
    Except CompileError (Compiled source) := do
  let checked ← (Functions.check source).mapError .source
  let (instructions, blocks) ← lowerInstructions checked.tree 0 checked.actions manifest
  let linked := Compile.Closure.VarNames.attach checked.tree blocks
  let table ← (Compile.Closure.Run.lowerTable linked).mapError .functionBody
  return ⟨checked, retainDeletedNameReads (retainFunctionAttributes
    (retainFunctionModules (retainTupleOrigins instructions))), linked, table.val, table.property⟩

def compile (source : Source.Module) : Except CompileError (Compiled source) :=
  compileWithLocalModules source none

def embed : Core.Module.Value → Value
  | .int value => .int value
  | .bool value => .bool value
  | .none => .none

def seed (globals : Core.Module.Globals) (heap : Heap := .empty) : Session :=
  ⟨fun name => (globals.lookup name).map embed, heap, .empty, .missing, none⟩

def tupleBinding (session : Session) : Option Core.Module.TupleDispatch.TypeBinding :=
  (session.globals "tuple").map fun
    | .none => .noneValue
    | .closureTuple _ | .closureCell _ | .closureTupleData _ | .classMethod _ => .nonCallable
    | .localModule _ | .int _ | .bool _ | .float64 _ | .text _ | .bytes _ | .tuple _ | .functionTuple .. | .tupleObject _ | .collectedTuple _ | .listPairTuple _ | .assertionTuple _
    | .exceptionInstance _ | .dictionary _ | .dictionaryData _ | .namespaceDictionaryData _ | .linkedInstanceData .. | .stockObject _ => .nonCallable
    | .linkedInstance _ | .tupleIterator _ | .listIterator _ | .tupleIteratorData _ | .listIteratorData _ | .exceptionTypeTuple _ | .updateSequence _ | .flatList _ | .flatListData .. | .nestedListData .. | .dictionaryView _ | .dictionaryViewData .. | .stockSet _ | .stockSetData _
    | .rangeRef .. | .rangeState .. | .liveIterator _ | .liveIteratorData _ => .nonCallable
    | .generatorFunction _ | .classMethodAccess _
    | .exceptionClass _ | .function _ | .linkedClass _ | .boundMethod _ | .stockObjectClass | .stockTypeClass | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => .outsideProfile

def tupleLookup (session : Session) : TupleChain.Lookup :=
  ⟨fun _ => tupleBinding session, fun name => (session.globals name).map TupleChain.Compared.ofClosure⟩

def checkTupleChain {scope : Scope} (session : Session) (test : TupleChainTest scope) : Except Completion Unit :=
  match (TupleChain.evaluate (tupleLookup session) test).result with
  | .ok true => .ok ()
  | .ok false => .error .assertionError
  | .error error => .error ((TupleChain.runtimeError? error).elim .scalarProfile .raised)

def checkTextSliceGuard (session : Session) (test : TextSlice.Guard) : Except Completion Unit :=
  (test.eval session.globals (fun
    | .text value => some value
    | _ => none)).mapError fun
      | .missingName name => .raised (.nameError name)
      | .zeroStep => .raised .zeroSliceStep
      | .outsideTextProfile | .reachedRaise => .scalarProfile

def scalar? : Value → Option Core.Module.Value := Value.scalar?

def evaluate {scope : Scope} (session : Session) : Operand scope → Except Completion Value
  | .integer value => .ok (.int value)
  | .boolean value => .ok (.bool value)
  | .none_ => .ok .none
  | .read name _ =>
    match session.globals name with
    | some value => .ok value
    | none => .error (.raised (.nameError name))
  | .binary op lhs rhs => do
    let first ← evaluate session lhs
    let second ← evaluate session rhs
    let some left := scalar? first | throw .scalarProfile
    let some right := scalar? second | throw .scalarProfile
    match (ModuleEntry.Run.operator op).eval left right with
    | .ok value => .ok (embed value)
    | .error (.arithmetic error) => .error (.raised (.arithmetic error))
    | .error (.nameError name) => .error (.raised (.nameError name))
    | .error .assertionError => .error .assertionError
    | .error .unsupportedArithmetic => .error .scalarProfile
    | .error .unsupportedIdentity => .error .scalarProfile
  | .identityChain left links =>
    let singleton value := (scalar? value).bind Core.Module.Value.singleton?
    (Core.Module.Identity.project singleton .scalarProfile (evaluate session left)).bind fun first =>
      (Core.Module.Identity.scan first (links.attach.map fun link =>
        (link.val.1, fun _ => Core.Module.Identity.project singleton .scalarProfile (evaluate session link.val.2)))).map .bool
termination_by operand => sizeOf operand
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | have smaller := Core.Module.Identity.sizeOf_operand_lt link.property
      omega

def lowerDictionaryInput {layout : Layout} : DictionaryInput → Core.Closure.Executor.Operand layout
  | .global name => .readGlobal name
  | .display entries => .dictionaryDisplay entries

def lowerSetDisplay {layout : Layout}
    (items : List (Core.Module.Dictionary.UpdateItem Core.Closure.GlobalTupleItem)) :
    Core.Closure.Executor.Operand layout :=
  .setDisplay (Id.run (items.mapM (Core.Module.Dictionary.UpdateItem.mapM
    (pure ∘ Core.Closure.GlobalTupleItem.lower))))

def SetSide.emit {layout : Layout} (destination : Slot layout) (next : Body layout) : SetSide → Body layout
  | .display items => .store destination (lowerSetDisplay items) next
  | .scalar operand => .store destination operand.lower next
  | .call name arguments =>
    .call destination (.readGlobal name) (arguments.map Core.Module.Functions.Operand.lower) next
  | .attributeCall read arguments =>
    .call destination read.lower (arguments.map Core.Module.Functions.Operand.lower) next

def emitSetAlgebra {layout : Layout} (left right : Slot layout) (op : SetOperator)
    (lhs rhs : SetSide) (next : Core.Closure.Executor.Operand layout → Body layout) : Body layout :=
  lhs.emit left (rhs.emit right (next (.setAlgebra op (.slot left) (.slot right))))

def Argument.emit {layout : Layout} (destination scratch : Fin layout.locals) (next : Body layout) :
    Argument → Body layout
  | .iterRange inputs =>
    let saved := Slot.local destination
    .store saved (.readGlobal "iter") <|
      .call (.local scratch) (.readGlobal "range") (inputs.map fun value => .literal (.int value)) <|
        .call saved (.read saved) [.read (.local scratch)] next
  | .iterListDisplay items =>
    let saved := Slot.local destination
    .store saved (.readGlobal "iter") <|
      .store (.local scratch) (.flatListDisplay (items.map Core.Closure.GlobalTupleItem.lower)) <|
        .call saved (.read saved) [.read (.local scratch)] next
  | .iterTuple items => .call (.local destination) (.readGlobal "iter") [.literal (.tuple items)] next
  | .iterText value => .call (.local destination) (.readGlobal "iter") [.literal (.text value)] next
  | .dictionaryKeysList receiver =>
    let saved := Slot.local destination
    .store saved (.readGlobal "list") <|
      .call (.local scratch) (.readAttribute (.global receiver) "keys") [] <|
        .call saved (.read saved) [.read (.local scratch)] next
  | .explicitRangeList inputs => .store (.local destination) (.explicitRangeList inputs) next
  | .explicitRangeListStop stop => .store (.local destination) (.explicitRangeListStop stop) next
  | .callRangeStop callee stop following =>
    let saved := Slot.local destination
    .store saved (.readGlobal callee) <|
      .store (.local scratch) (.rangeStop stop) <|
        .call saved (.read saved) [.read (.local scratch), .readGlobal following] next
  | .scalar operand => .store (.local destination) operand.lower next
  | .reciprocalDyadic value => .store (.local destination) (.literal (.float64 value)) next
  | .dictionaryGet test => .store (.local destination) (.dictionaryGet test) next
  | .listIntIndex receiver index => .store (.local destination) (.listIntIndex receiver index) next
  | .dictionaryDisplay entries => .storeDictionary destination entries next
  | .flatListDisplay items =>
    .store (.local destination) (.flatListDisplay (items.map Core.Closure.GlobalTupleItem.lower)) next
  | .setAlgebra op lhs rhs =>
    emitSetAlgebra (.local destination) (.local scratch) op lhs rhs (fun operand =>
      .store (.local destination) operand next)
  | .setDisplay items => .store (.local destination) (lowerSetDisplay items) next
  | .updateSequence value =>
    let lowered := Id.run (value.mapM (pure ∘ Core.Closure.GlobalTupleItem.lower))
    .store (.local destination) (.updateSequence lowered) next
  | .argumentTuple items => .store (.local destination) (.argumentTuple (items.map Core.Closure.GlobalTupleItem.lower)) next
  | .dictionaryNot operand => .store (.local destination) (.stockNot (lowerDictionaryInput operand)) next
  | .callDictionary name entries =>
    .call (.local destination) (.readGlobal name) [.dictionaryDisplay entries] next
  | .dictionaryMembership negated key receiver =>
    .store (.local destination) (.dictionaryMembership negated key.lower receiver.lower) next
  | .call name arguments => .call (.local destination) (.readGlobal name)
      (arguments.map Core.Module.Functions.Operand.lower) next
  | .nullaryInteger plan => plan.emit (.local destination) (.local scratch) next
  | .chainedNullary factory =>
    let saved := Slot.local destination
    .call saved (.readGlobal factory) [] (.call saved (.read saved) [] next)
  | .callIndex name argument key =>
    let saved := Slot.local destination
    .call saved (.readGlobal name) [argument.lower] (.store saved (.sequenceIndex (.read saved) key.lower) next)
  | .attribute read => .store (.local destination) read.lower next
  | .attributeCall read arguments => .call (.local destination) read.lower
      (arguments.map Core.Module.Functions.Operand.lower) next

  | .callAttribute name read arguments =>
    .store (.local destination) (.readGlobal name) <|
      .call (.local scratch) read.lower (arguments.map Core.Module.Functions.Operand.lower) <|
        .call (.local destination) (.read (.local destination)) [.read (.local scratch)] next

def prepareNativeModuleBody (session : Session) (body : Body ⟨1, 0, 0⟩) : Invocation :=
  let frame : Frame ⟨1, 0, 0⟩ := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation .discard (.running session.heap frame body [])

abbrev prepareLocalImport := prepareNativeModuleBody

/-- Evaluate the outer source and acquire the iterator before publishing a
fresh generator. No generator element is evaluated by this invocation. -/
def prepareIdentityGeneratorBinding (session : Session) (name stop : String) : Invocation :=
  let slot : Slot ⟨1, 0, 0⟩ := .local 0
  let invocation := prepareNativeModuleBody session
    (.store slot (.rangeStop stop) (.ret (.identityGenerator slot)))
  { invocation with destination := .bindGlobal name }

def prepareModuleEvaluation (session : Session) (action : ModuleEvaluation) : Invocation :=
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  session.invocation action.destination (.running session.heap frame (.ret action.operand) [])

/-- Save the target value before starting the RHS. The result is published
by the module invocation only after the arithmetic returns. -/
def prepareAugmentedAssignment (session : Session) (name : String) (op : Core.Closure.IntegerAugment)
    (right : Argument) (trackTuple : Bool := false) : Invocation :=
  let layout : Layout := ⟨3, 0, 0⟩
  let left : Slot layout := .local 0
  let rhs : Fin layout.locals := 1
  let finish := Body.ret (.augment op left (.local rhs))
  let evaluate := match trackTuple, right with
    | true, .argumentTuple items => Body.store (.local rhs)
        (.trackedTuple (items.map Core.Closure.GlobalTupleItem.lower) (!(items.any Core.Closure.GlobalTupleItem.isRead))) finish
    | _, _ => right.emit rhs 2 finish
  let body := Body.store left (.readGlobal name) evaluate
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation (.bindGlobal name) (.running session.heap frame body [])

def prepareTextAssertion (session : Session) : TextAssertion.Plan → Invocation
  | .discard call => prepareModuleEvaluation session ⟨.discard, call⟩
  | .assertion test none => prepareModuleEvaluation session ⟨.assert, TextAssertion.checkedTruth test⟩
  | .assertion test (some message) =>
    let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
    let body := Body.tryExcept ⟨[.assert (TextAssertion.checkedTruth test) (some message)], [], []⟩
      (.ret (.literal .none))
    session.invocation .discard (.running session.heap frame body [])

def prepareSequenceRead (session : Session) (destination : Core.Module.Functions.Destination)
    (read : SequenceIndex) : Invocation :=
  prepareModuleEvaluation session ⟨destination, read.lower⟩

def prepareSetBinding (session : Session) (name : String) (op : SetOperator)
    (left right : SetSide) : Invocation :=
  let layout : Layout := ⟨2, 0, 0⟩
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  let body := emitSetAlgebra (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩) op left right Body.ret
  session.invocation (.bindGlobal name) (.running session.heap frame body [])

/-- Evaluate the display expressions into private slots before constructing the
dictionary. The destination is bound only when the invocation returns. -/
def prepareComputedDictionary (session : Session) (name : String) (items : List Argument) : Invocation :=
  let layout : Layout := ⟨items.length + 1, 0, 0⟩
  let scratch : Fin layout.locals := ⟨0, Nat.zero_lt_succ _⟩
  let slots : List (Fin layout.locals) := (List.finRange items.length).map fun i =>
    ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
  let result := Body.ret (.computedDictionary (slots.map fun slot => .slot (.local slot)))
  let body := (slots.zip items).foldr (fun (slot, item) next => item.emit slot scratch next) result
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation (.bindGlobal name) (.running session.heap frame body [])

/-- Evaluate each operand into a private slot before running the existing
indexed mutation against the reached heap. -/
def prepareItemMutation (session : Session) (operation : ItemMutation Argument) : Invocation :=
  let layout : Layout := ⟨4, 0, 0⟩
  let source : Fin layout.locals := ⟨0, by decide⟩
  let receiver : Fin layout.locals := ⟨1, by decide⟩
  let key : Fin layout.locals := ⟨2, by decide⟩
  let scratch : Fin layout.locals := ⟨3, by decide⟩
  let read (slot : Fin layout.locals) : Core.Closure.Executor.Operand layout := .read (.local slot)
  let finish (prepared : ItemMutation (Core.Closure.Executor.Operand layout)) : Body layout :=
    .mutate prepared.native (.ret (.literal .none))
  let body := match operation with
    | .store value target index =>
      let store := finish (.store (read source) (read receiver) (read key))
      value.emit source scratch (target.emit receiver scratch (index.emit key scratch store))
    | .storeAttribute value target field =>
      let store := finish (.storeAttribute (read source) (read receiver) field)
      value.emit source scratch (target.emit receiver scratch store)
    | .delete target index =>
      target.emit receiver scratch (index.emit key scratch (finish (.delete (read receiver) (read key))))
    | .augmentListInt name target index delta =>
      target.emit receiver scratch (finish (.augmentListInt name (read receiver) index delta))
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation .discard (.running session.heap frame body [])

/-- Validate the saved sequence before any destination write. The remaining
stores only read that exact sequence and update the module namespace. -/
def prepareUnpack (session : Session) (plan : SequenceUnpack Argument) : Invocation :=
  let layout : Layout := ⟨2, 0, 0⟩
  let source : Fin layout.locals := ⟨0, by decide⟩
  let scratch : Fin layout.locals := ⟨1, by decide⟩
  let saved := Slot.local source
  let stores := plan.names.zipIdx.foldr (fun (name, index) next =>
    Body.storeGlobal name (.sequenceIndex (.read saved) (.literal (.int (Int.ofNat index)))) next)
    (.ret (.literal .none))
  let body := plan.source.emit source scratch (.store saved (.checkUnpack (.slot saved) plan.names.length) stores)
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation .discard (.running session.heap frame body [])

/-- Save the left operand before evaluating the right operand in the reached
heap. The literal conjunction reuses the saved left operand's truth value. -/
def prepareCallAssertion (session : Session) (plan : CallAssertionPlan) : Invocation :=
  let layout : Layout := ⟨3, 0, 0⟩
  let left : Fin layout.locals := ⟨0, by decide⟩
  let right : Fin layout.locals := ⟨1, by decide⟩
  let scratch : Fin layout.locals := ⟨2, by decide⟩
  let lhs := Core.Closure.Executor.NameRead.slot (.local left)
  let rhs := Core.Closure.Executor.NameRead.slot (.local right)
  let tail := match plan.test with
    | .equal operand => Body.store (.local right) operand.lower (.ret (.scalarEquality lhs rhs))
    | .classIs name => .ret (.classIs lhs (.global name))
    | .dictionaryEqual operand => operand.emit right scratch (.ret (.dictionaryEquality lhs rhs))
    | .andBoolean true => .ret (.read (.local left))
    | .andBoolean false => .ret (.literal (.bool false))
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation .assert (.running session.heap frame (plan.call.emit left scratch tail) [])

/-- The caller holds the real return and reads the expected operand only
on a successful resumption. Neither private slot publishes a name. -/
def prepareImmediateLambdaAssertion (session : Session) (fn : TopFunction)
    (arguments : List Core.Module.Functions.Operand) (expected : Core.Module.Functions.Operand) : Invocation :=
  let layout : Layout := ⟨2, 0, 0⟩
  let left : Slot layout := .local 0
  let right : Slot layout := .local 1
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  let body := Body.call left (.literal fn.value) (arguments.map Core.Module.Functions.Operand.lower)
    (.store right expected.lower (.ret (.scalarEquality (.slot left) (.slot right))))
  session.invocation .assert (.running session.heap frame body [])

/-- Save the outer value first. The caller's private slots receive the actual
linked return and its attribute; the outer call uses the saved value. -/
def prepareInlineFunctionActual (session : Session) (site : InlineFunctionActual.Site)
    (fn : TopFunction) : Except Core.Closure.Failure Invocation := do
  let outer ← session.readLiveName site.outer
  let (inner, actual, heap) ← InlineFunctionActual.prepare session.heap session.readLiveName site fn.closure
  let layout : Layout := ⟨2, 0, 0⟩
  let receiver : Slot layout := .local 0
  let selected : Slot layout := .local 1
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  let body := Body.call receiver (.literal inner) [.literal (.function actual)]
    (.store selected (.readAttribute (.slot receiver) site.field)
      (.call receiver (.literal outer) [.read selected, .literal (.int site.expected)] (.ret (.read receiver))))
  return (session.reached heap).invocation .discard (.running heap frame body [])

/-- Return the actual comparison result without settling a false test yet. -/
def prepareChainedCondition (session : Session) (test : CallAssertionPlan) : Invocation :=
  { prepareCallAssertion session test with destination := .discard }

/-- Execute the message's two calls using the same private returned-callee slot. -/
def prepareAssertionMessage (session : Session) (factory : String) : Invocation :=
  prepareNativeModuleBody session ((Argument.chainedNullary factory).emit 0 0 (.ret (.read (.local 0))))

/-- Save the outer callable first and evaluate each argument once in source
order. The scratch slots are private to this frame and use no shared cells. -/
def prepareNestedCallThen (session : Session) (destination : Core.Module.Functions.Destination)
    (arguments : List Argument)
    (prepare : {layout : Layout} → Slot layout → Body layout → Body layout)
    (after : {layout : Layout} → Slot layout → Body layout) : Invocation :=
  let layout : Layout := ⟨arguments.length + 2, 0, 0⟩
  let callee : Slot layout := .local ⟨0, by change 0 < arguments.length + 2; omega⟩
  let scratch : Fin layout.locals := ⟨1, by change 1 < arguments.length + 2; omega⟩
  let result : Slot layout := .local scratch
  let slots : List (Fin layout.locals) := (List.finRange arguments.length).map fun i =>
    ⟨i.val + 2, Nat.add_lt_add_right i.isLt 2⟩
  let invoke := Body.call result (.read callee) (slots.map fun slot => .read (.local slot)) (after result)
  let body := (slots.zip arguments).foldr (fun (slot, argument) next => argument.emit slot scratch next) invoke
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation destination (.running session.heap frame (prepare callee body) [])

def prepareNestedCallWith (session : Session) (destination : Core.Module.Functions.Destination)
    (arguments : List Argument)
    (prepare : {layout : Layout} → Slot layout → Body layout → Body layout) : Invocation :=
  prepareNestedCallThen session destination arguments prepare fun result => .ret (.read result)

/-- The getter's return occupies a private caller slot. The next call reads
that slot, not the wrapper or either source actual. No temporary global. -/
def prepareClassMethodChain (session : Session) (read : Attribute) (arguments : List Argument) : Invocation :=
  prepareNestedCallThen session .discard arguments (fun callee body => .store callee read.lower body)
    fun result => .call result (.read result) [] (.ret (.read result))

def prepareNestedCall (session : Session) (destination : Core.Module.Functions.Destination)
    (name : String) (arguments : List Argument) : Invocation :=
  prepareNestedCallWith session destination arguments fun callee body => .store callee (.readGlobal name) body

/-- Finish the factory call into the private callee slot before any outer operands. -/
def prepareChainedCall (session : Session) (destination : Core.Module.Functions.Destination)
    (factory : String) (inputs : List Core.Module.Functions.Operand) (arguments : List Argument) : Invocation :=
  prepareNestedCallWith session destination arguments fun callee body =>
    .call callee (.readGlobal factory) (inputs.map Core.Module.Functions.Operand.lower) body

/-- A nullary stock bound call on a live exhausted iterator raises a fresh
exception before the rest of the assertion is evaluated. This witness is
usable only in the inactive protected module suite. -/
def directExhaustion (heap : Heap) (globals : Core.Closure.Executor.GlobalLookup)
    (plan : CallAssertionPlan) : Bool :=
  match plan.call with
  | .attributeCall ⟨.global receiver, field⟩ [] =>
    match readGlobalAttribute heap globals receiver field with
    | .ok (.boundIteratorNext identity) =>
      Core.Closure.Iterator.remaining? heap identity == some []
    | _ => false
  | _ => false

/-- The receiver call, when present, runs once through normal linked dispatch.
Only its successful result reaches the attribute read and destination binding. -/
def prepareClosureBinding (session : Session) (destination receiver : String) (call : Bool)
    (projection : Option (Core.Module.Functions.Operand × Bool)) : Invocation :=
  let layout : Layout := ⟨1, 0, 0⟩
  let slot : Slot layout := .local ⟨0, by decide⟩
  let closure := Core.Closure.Executor.Operand.readAttribute (if call then .slot slot else .global receiver) "__closure__"
  let read := match projection with
    | none => Body.ret closure
    | some (key, exactClass) =>
      let indexed := Core.Closure.Executor.Operand.closureIndex closure key.lower
      if exactClass then Body.store slot indexed (.ret (.readStockClass (.slot slot))) else .ret indexed
  let body := if call then Body.call slot (.readGlobal receiver) [] read else read
  let frame : Frame layout := ⟨fun _ => none, Fin.elim0, Fin.elim0⟩
  session.invocation (.bindGlobal destination) (.running session.heap frame body [])

/-- The native error and the reached stock-call witness must both agree.
Other failures keep their original payload and heap. -/
def recordFreshStop (fresh : Bool) (heap : Heap) : RuntimeError → RuntimeError × Heap
  | error@(.raisedInstance (.empty .stopIteration)) =>
    if fresh then Core.Closure.Exception.unchainedStopIteration heap else (error, heap)
  | error => (error, heap)

def readContextIdentity {scope : Scope} (heap : Heap) (globals : Core.Closure.Executor.GlobalLookup)
    (test : ExceptionalTry.ContextTest scope) : Except Core.Closure.Failure Bool := do
  let actual ← Core.Module.Identity.project (fun v => v.scalar?.bind Core.Module.Value.singleton?)
    .unsupportedExceptionContext (readGlobalAttribute heap globals test.receiver Core.Closure.Exception.contextAttribute)
  Core.Module.Identity.scan actual [(test.operator, fun _ => .ok .none_)]

inductive TryPhase (scope : Scope) where
  | body (handlers : List (ExceptionalTry.Arm (TryStep scope))) (otherwise cleanup : List (TryStep scope))
  | arm (cleanup : List (TryStep scope)) (target : Option String) (active : Option Completion)
  | cleanup (pending : Completion)
  | resume (inner : TryPhase scope) (remaining : List (TryStep scope)) (outer : TryPhase scope)

def TryPhase.inactiveBody {scope : Scope} : TryPhase scope → Bool
  | .body .. => true
  | .resume inner _ _ => inner.inactiveBody
  | _ => false

inductive TryState (scope : Scope) where
  | suite (session : Session) (steps : List (TryStep scope)) (phase : TryPhase scope)
  | calling (invocation : Invocation) (steps : List (TryStep scope)) (phase : TryPhase scope) (freshStop : Bool)
  | done (session : Session) (completion : Completion)

inductive AssertionStage where
  | condition (messageFactory : String)
  | message
  | returnedNone
  | instanceMembership (key : Core.Text) (negated : Bool) (message : Option Core.Text)
  | orderingBoolean
  | indexResult (saved : LinkedIndex.Saved)

inductive SelectedTarget (scope : Scope) where
  | direct
  | protectedBody (steps : List (TryStep scope)) (phase : TryPhase scope)

structure AdjacentTupleSite (scope : Scope) where
  site : SelectedTupleEquality.Site
  destination : Core.Module.Functions.Destination
  arguments : List Argument
  target : SelectedTarget scope
  /-- A protected body has one separate, write-free entry transition. -/
  enterTry : Bool

def AdjacentTupleSite.check? {scope : Scope} (publishedName : String)
    (instruction : Instruction scope) : Option (AdjacentTupleSite scope) := do
  let checked := fun destination outer arguments target enterTry => do
    let site ← SelectedTupleEquality.Site.check? destination outer arguments
    if site.inner = publishedName then some (⟨site, destination, arguments, target, enterTry⟩ : AdjacentTupleSite scope)
    else none
  match instruction with
  | .nestedCall destination outer arguments => checked destination outer arguments .direct false
  | .keywordTuple site =>
    if site.inner = publishedName then some ⟨site, .discard, [], .direct, false⟩ else none
  | .tryCalls plan =>
    match plan.body with
    | .nested destination outer arguments :: steps =>
      checked destination outer arguments (.protectedBody steps (.body plan.handlers plan.otherwise plan.cleanup)) true
    | _ => none
  | _ => none

/-- Unlike initial publication, a settled comparison can only continue into
another direct comparison, not into a newly entered protected body. -/
def AdjacentTupleSite.nextDirect? {scope : Scope} (name : String) :
    List (Instruction scope) → Option (AdjacentTupleSite scope × List (Instruction scope))
  | (next@(.nestedCall ..)) :: tail | (next@(.keywordTuple ..)) :: tail =>
    (AdjacentTupleSite.check? name next).map (·, tail)
  | _ => none

/-- Only a discarded flat call with names for the exception type and the
same just-published callback can consume the publication witness. -/
def SelectedCallback.Site.check? {scope : Scope} (publishedName : String) :
    Instruction scope → Option SelectedCallback.Site
  | .call .discard outer (.readGlobal expected :: .readGlobal callback :: actuals) =>
    if callback == publishedName && decide (actuals.length ≤ 4) &&
        actuals.all (fun | .readGlobal _ | .literal (.int _) => true | _ => false) then
      some ⟨outer, expected, callback, actuals⟩
    else none
  | _ => none

inductive State (scope : Scope) where
  | ready (session : Session) (instructions : List (Instruction scope))
  /-- A live publication witness, first supplied by publication and retained
  only by a successful direct selected comparison without writes. -/
  | afterPublication (session : Session) (closure : Core.Closure.Function) (site : AdjacentTupleSite scope)
      (remaining : List (Instruction scope))
  | selectedTupleCall (progress : SelectedTupleEquality.Progress) (target : SelectedTarget scope)
      (remaining : List (Instruction scope))
  | afterCallbackPublication (session : Session) (closure : Core.Closure.Function) (site : SelectedCallback.Site)
      (remaining : List (Instruction scope))
  | selectedCallback (session : Session) (selected : SelectedCallback.Selected) (active : SelectedTupleEquality.Active)
      (remaining : List (Instruction scope))
  | calling (invocation : Invocation) (remaining : List (Instruction scope))
  /-- The invocation records module settlement data; the in-flight heap,
  stack and frame live in the finite state until settlement. -/
  | callingFinite (invocation : Invocation) (active : Core.Closure.Finite.Executor.State)
      (remaining : List (Instruction scope))
  | callingAssertion (invocation : Invocation) (stage : AssertionStage) (remaining : List (Instruction scope))
  | callingAssertionFinite (invocation : Invocation) (active : Core.Closure.Finite.Executor.State)
      (stage : AssertionStage) (remaining : List (Instruction scope))
  | trying (progress : TryState scope) (remaining : List (Instruction scope))
  | finished (session : Session) (completion : Completion)

def checkAssertion {scope : Scope} (session : Session) (operand : Operand scope)
    (expectedTruth : Bool) : Except Completion Unit :=
  (evaluate session operand).bind fun value =>
    if Core.Module.Functions.truth value session.heap = expectedTruth then .ok () else .error .assertionError

def assertOperand {scope : Scope} (session : Session) (operand : Operand scope)
    (expectedTruth : Bool) (remaining : List (Instruction scope)) : State scope :=
  match checkAssertion session operand expectedTruth with
  | .ok () => .ready session remaining
  | .error error => .finished session error

def scalarStep {scope : Scope} (session : Session) : ModuleEntry.Action scope → Except Completion Session
  | .assign name _ operand => (evaluate session operand).map (session.bindGlobal name)
  | .assertion operand => (checkAssertion session operand true).map fun _ => session

def tupleForInt? : Value → Option Int
  | .int value => some value
  | _ => none

def tupleForText? : Value → Option Core.Text
  | .text value => some value
  | _ => none

def tupleForTest {scope : Scope} (session : Session) (test : TupleFor.Test scope) : Except Completion Bool :=
  test.eval (evaluate session) (fun value => Core.Module.Functions.truth value session.heap)
    tupleForInt? tupleForText? .scalarProfile

/-- The protected disjunction only observes stock scalar truth. An
unprojectable or user-defined truth operation is not a false guard. -/
def protectedNameGuard {scope : Scope} (session : Session) (test : TupleFor.Test scope) : Except Completion Bool :=
  let read operand := do
    let value ← evaluate session operand
    match value with
    | .int _ | .bool _ | .none | .text _ => return value
    | _ => throw .scalarProfile
  test.eval read (fun value => Core.Module.Functions.truth value session.heap) tupleForInt? tupleForText? .scalarProfile

def tupleForAssignment {scope : Scope} (session : Session) (operand : Operand scope) : Except Completion Int := do
  let value ← evaluate session operand
  match tupleForInt? value with
  | some result => return result
  | none => throw .scalarProfile

/-- Use the exact integer subtraction already checked for name updates.
The result is only stored by the caller, after both reads and tag checks. -/
def tupleForDifference {scope : Scope} (session : Session) (left right : Operand scope) : Except Completion Int := do
  let lhs ← evaluate session left
  let rhs ← evaluate session right
  match Core.Closure.IntegerAugment.eval .sub lhs rhs with
  | .ok (.int result) => return result
  | _ => throw .scalarProfile

def tupleForAugment {scope : Scope} (session : Session) (binding : TupleFor.Target scope)
    (op : Core.Closure.IntegerAugment) (delta : Int) : Except Completion Int := do
  let left ← evaluate session (.read binding.val binding.reference)
  match Core.Closure.IntegerAugment.eval op left (.int delta) with
  | .ok (.int result) => return result
  | _ => throw .scalarProfile

/-- Check the live stock receiver before evaluating the argument. The existing
list preparation commits at the same address, with no fresh allocation. -/
def tupleForAppend {scope : Scope} (session : Session) (receiver : TupleFor.Target scope)
    (source : Operand scope) : Except Completion Heap := do
  let .flatList object ← evaluate session (.read receiver.val receiver.reference) | throw .scalarProfile
  let some _ := session.heap.flatListContents? object | throw .scalarProfile
  let value ← tupleForAssignment session source
  match Core.Closure.Executor.commitFlatListCall .ordinary session.heap .append object (.int value) with
  | .ok _ reached => return reached
  | .error _ _ => throw .scalarProfile

def TryPhase.active? {scope : Scope} : TryPhase scope → Option Completion
  | .arm _ _ active => active
  | .cleanup pending => if pending.isPythonError then some pending else none
  | .body .. => none
  | .resume inner _ outer => inner.active?.orElse fun _ => outer.active?

def raiseValue : Value → ExceptionalTry.RaiseValue
  | .exceptionClass kind => .stockClass kind
  | .exceptionInstance value => .exceptionInstance value
  | .function _ | .linkedClass _ | .boundMethod _ | .stockObjectClass | .stockTypeClass | .assertEqualHelper | .assertIsHelper | .assertIsNotHelper | .assertTrueHelper | .assertFalseHelper | .assertFailHelper | .stockHasattr | .stockIsinstance | .stockBuiltin _ | .stockStrClass | .stockBoolClass | .stockListClass | .stockDictClass | .stockSetClass | .assertInHelper | .assertNotInHelper | .stockIterator _ | .boundIteratorNext _ | .boundDictionary .. | .assertRaisesHelper _ => .otherCallable
  | _ => .nonCallable

def raiseText? : Value → Option Core.Text
  | .text text => some text
  | _ => none

def exceptionalStep {scope : Scope} (session : Session) : ExceptionalTry.Step scope → Except Completion Session
  | .scalar action => scalarStep session action
  | .raiseName operand => .error ((operand.checkedError session.globals raiseValue).elim .scalarProfile .raised)
  | .raiseCall call => .error ((call.error session.globals raiseValue raiseText?).elim .scalarProfile .raised)
  | .raiseInactive => .error (.raised .noActiveException)
  | .deleteName name _ => (session.deleteGlobal name).mapError .raised
  | .assertExceptionClass test =>
    let read name := (session.readLiveName name).mapError fun
      | .defined error => Completion.raised error
      | _ => .scalarProfile
    match test.evaluate read
        (fun | .exceptionInstance value => some value.classify | _ => none)
        (fun | .exceptionClass kind => some kind | _ => none) .scalarProfile with
    | .ok true => .ok session
    | .ok false => .error .assertionError
    | .error error => .error error

abbrev handlerClass := Core.Closure.Exception.handlerClass

def matchHandler (session : Session) (error : Completion) (name : String) : Except Completion Bool :=
  let matchType actual :=
    (ExceptionalTry.matchClass session.globals handlerClass actual name).mapError
      (fun failure => failure.elim .scalarProfile .raised)
  match error with
  | .assertionError => matchType .assertionError
  | .raised raised => matchType raised.classify
  | _ => .error .scalarProfile

def tupleForRaiseName {scope : Scope} (session : Session) (operand : ExceptionalTry.RaiseName scope) :
    Except Completion Session := exceptionalStep session (.raiseName operand)

def tupleForOps (scope : Scope) :
    Core.Control.BoundedFor.Operations (TupleFor.Target scope) (TupleFor.Atom scope) (TupleFor.Test scope) Session Completion where
  bind := fun session binding value => session.bindGlobal binding.val (.int value)
  perform := fun session action => match action with
    | .assign binding operand =>
      (tupleForAssignment session operand).map fun value => session.bindGlobal binding.val (.int value)
    | .assignText binding value => .ok (session.bindGlobal binding.val (.text value))
    | .subtract binding left right =>
      (tupleForDifference session left right).map fun value => session.bindGlobal binding.val (.int value)
    | .augment binding op delta =>
      (tupleForAugment session binding op delta).map fun value => session.bindGlobal binding.val (.int value)
    | .appendInt receiver operand =>
      (tupleForAppend session receiver operand).map fun heap => { session with heap }
    | .assertion test => do
      if ← tupleForTest session test then return session else throw .assertionError
    | .raiseName operand => tupleForRaiseName session operand
  decide := tupleForTest
  matchError := fun session error filter => matchHandler session error filter.val
  deliverable := Completion.isPythonError
  inactiveRaise := .raised .noActiveException
  invalidExit := .scalarProfile

def Completion.handlerInstance? : Completion → Option Core.Closure.ExceptionInstance
  | .assertionError => some (.empty .assertionError)
  | .raised error => error.handlerInstance?
  | _ => none

def bindCaught (session : Session) (name : String) (pending : Completion) : Except Completion Session :=
  pending.handlerInstance?.elim (.error .scalarProfile) fun value =>
    .ok (session.bindGlobal name (.exceptionInstance value))

/-- Handler cleanup is idempotent. Remove a module binding if present,
restoring builtin fallback just as for explicit deletion. -/
def clearHandlerTarget (session : Session) (name : String) : Session :=
  (session.deleteGlobal name).toOption.getD session

def handlerOperations : ExceptionalTry.HandlerOperations Session Completion :=
  ⟨matchHandler, bindCaught, clearHandlerTarget⟩

def runExceptionalTry {scope : Scope} (session : Session) (plan : ExceptionalTry.Plan (ExceptionalTry.Step scope)) :
    ExceptionalTry.Outcome Session Completion :=
  ExceptionalTry.run (ExceptionalTry.runSuite exceptionalStep) Completion.isPythonError handlerOperations session plan

def tryCleanup {scope : Scope} (session : Session) (completion : Completion)
    (cleanup : List (TryStep scope)) : TryState scope :=
  if !cleanup.isEmpty && (completion == .normal || completion.isPythonError) then
    .suite session cleanup (.cleanup completion)
  else .done session completion

def finishTrySuite {scope : Scope} (session : Session) (completion : Completion) : TryPhase scope → TryState scope
  | .body handlers otherwise cleanup =>
    if completion == .normal then .suite session otherwise (.arm cleanup none none)
    else if completion.isPythonError then
      match ExceptionalTry.selectHandler matchHandler session completion handlers with
      | .ok none => tryCleanup session completion cleanup
      | .error failure => tryCleanup session failure cleanup
      | .ok (some selected) =>
        let bound := selected.target.elim (.ok session) fun name => bindCaught session name completion
        match bound with
        | .ok before => .suite before selected.body (.arm cleanup selected.target (some completion))
        | .error failure => tryCleanup session failure cleanup
    else .done session completion
  | .arm cleanup target _ => tryCleanup (target.elim session (clearHandlerTarget session)) completion cleanup
  | .cleanup pending => .done session (if completion == .normal then pending else completion)
  | .resume inner rest outer =>
    match finishTrySuite session completion inner with
    | .suite reached steps phase => .suite reached steps (.resume phase rest outer)
    | .calling invocation steps phase fresh => .calling invocation steps (.resume phase rest outer) fresh
    | .done reached .normal => .suite reached rest outer
    | .done reached failed => finishTrySuite reached failed outer

/-- Read the original list witness but use its current elements. Expansion
has no heap effect and publishes no tuple. -/
def expandStarredList (heap : Heap) (object : Core.Closure.FlatList) : Option (List Core.Module.TupleDispatch.Element) := do
  let contents ← heap.flatListContents? object
  if contents.length ≤ 8 then some contents else none

def prepareExpandedStarredCall (session : Session) (selected : Value)
    (contents : List Core.Module.TupleDispatch.Element) : Invocation :=
  session.prepareCall .discard (.literal selected) (contents.map fun item => .literal (Value.ofTupleElement item))

/-- Preserve the selected value, then read the sole spread and its live
list contents. The policy for non-list values is supplied by the checked
entry point; bad list witnesses and out-of-bound lists always refuse. -/
def prepareStarredCall (session : Session) (callee : String) (spread : Sum String Core.Module.Value)
    (nonList : Value → Value → Completion) : Except Completion Invocation :=
  let read := session.heap.lookupGlobal session.globals
  match read callee with
  | none => .error (.raised (.nameError callee))
  | some selected =>
    let actual := spread.elim (fun name => (read name).elim (.error (.raised (.nameError name))) Except.ok)
      (Except.ok ∘ embed)
    match actual with
    | .error error => .error error
    | .ok (.flatList object) =>
      match expandStarredList session.heap object with
      | some contents => .ok (prepareExpandedStarredCall session selected contents)
      | none => .error .scalarProfile
    | .ok argument => .error (nonList selected argument)

/-- For an actual resolved function, exact int/bool/None have no iteration
protocol. Keep the structured error instead of inventing a live qualname. -/
def protectedStarredNonListWith (table : CodeTable)
    (eligible : ∀ {layout}, Core.Closure.Dispatch.Definition Core.Closure.Executor.Body layout → Bool)
    (selected argument : Value) : Completion :=
  match selected, argument.scalar? with
  | .function closure, some scalar =>
    match Core.Closure.Dispatch.resolve table closure.code with
    | .ok definition =>
      if eligible definition then .raised (.starredArgumentNotIterable closure scalar) else .scalarProfile
    | .error fault => .codeFault fault
  | _, _ => .scalarProfile

def protectedStarredNonList (table : CodeTable) (selected argument : Value) : Completion :=
  protectedStarredNonListWith table (fun _ => true) selected argument

def prepareProtectedStarredDiscard (session : Session) (table : CodeTable) (callee : String)
    (spread : Sum String Core.Module.Value) : Except Completion Invocation :=
  prepareStarredCall session callee spread (protectedStarredNonList table)

/-- Both admitted operand forms are pure. Read the selected callee first,
then the actual once, from the same reached overlay as positional operands. -/
def prepareKeywordInputs (session : Session) (callee : String) (input : Sum String Int) :
    Except Core.Closure.RuntimeError (Value × Value) := do
  let read name := (session.heap.lookupGlobal session.globals name).elim (.error (.nameError name)) Except.ok
  let selected ← read callee
  let actual ← input.elim read (Except.ok ∘ Value.int)
  return (selected, actual)

/-- Only an exact nullary declaration can reject an explicit keyword here.
Reuse code resolution and the binder's capture validation, but do not
construct a positional argument list, argument dictionary or callee frame. -/
def rejectNullaryKeyword (table : CodeTable) (heap : Heap) (keyword : String) : Value → Completion
  | .function closure =>
    match Core.Closure.Dispatch.resolve table closure.code with
    | .error fault => .codeFault fault
    | .ok definition =>
      if definition.exactNullary && definition.parameters.slots.isEmpty && !definition.collectPositionals &&
          definition.savedPositionals.isNone then
        match Core.Closure.Call.firstDangling closure heap with
        | some identity => .executorFault (.danglingCell identity)
        | none => .raised (.unexpectedKeyword closure keyword)
      else .scalarProfile
  | _ => .scalarProfile

def prepareProtectedKeywordDiscard (table : CodeTable) (session : Session) (callee keyword : String)
    (input : Sum String Int) : Completion :=
  match prepareKeywordInputs session callee input with
  | .error error => .raised error
  | .ok (selected, _) => rejectNullaryKeyword table session.heap keyword selected

def advanceTry {scope : Scope} (table : CodeTable) : TryState scope → List Event × TryState scope
  | .done session completion => ([], .done session completion)
  | .suite session [] phase => ([], finishTrySuite session .normal phase)
  | .suite session (step :: rest) phase =>
    match step with
    | .localImport body =>
      ([], .calling (prepareLocalImport session body) rest phase false)
    | .plain action =>
      ([], match exceptionalStep session action with
        | .ok reached => .suite reached rest phase
        | .error failure => finishTrySuite session failure phase)
    | .augment update =>
      ([], match tupleForAugment session update.binding update.operator update.delta with
        | .ok value => .suite (session.bindGlobal update.binding.val (.int value)) rest phase
        | .error failure => finishTrySuite session failure phase)
    | .guarded test selected =>
      ([], match protectedNameGuard session test with
        | .ok true => .suite session (selected :: rest) phase
        | .ok false => .suite session rest phase
        | .error failure => finishTrySuite session failure phase)
    | .assertContext test =>
      ([], match readContextIdentity session.heap session.globals test with
        | .ok true => .suite session rest phase
        | .ok false => finishTrySuite session .assertionError phase
        | .error (.defined error) => finishTrySuite session (.raised error) phase
        | .error _ => finishTrySuite session (.executorFault .unsupportedExceptionContext) phase)
    | .sequenceRead destination read =>
      ([], .calling (prepareSequenceRead session destination read) rest phase false)
    | .evaluateList action =>
      ([], .calling (prepareModuleEvaluation session action) rest phase false)
    | .textAssertion plan =>
      ([], .calling (prepareTextAssertion session plan) rest phase false)
    | .sequenceUnpack plan =>
      ([], .calling (prepareUnpack session plan) rest phase false)
    | .itemMutation operation =>
      ([], .calling (prepareItemMutation session operation) rest phase false)
    | .enter plan =>
      ([], .suite session plan.body (.resume (.body plan.handlers plan.otherwise plan.cleanup) rest phase))
    | .reraise =>
      ([], finishTrySuite session (phase.active?.getD (.raised .noActiveException)) phase)
    | .assertCall plan =>
      let fresh := phase.inactiveBody && phase.active?.isNone && directExhaustion session.heap session.globals plan
      ([], .calling (prepareCallAssertion session plan) rest phase fresh)
    | .starredDiscard callee spread =>
      ([], match prepareProtectedStarredDiscard session table callee spread with
        | .ok invocation => .calling invocation rest phase false
        | .error completion => finishTrySuite session completion phase)
    | .keywordDiscard callee keyword input =>
      let completion := prepareProtectedKeywordDiscard table session callee keyword input
      let reached := session.reached session.heap
      ([], finishTrySuite reached completion phase)
    | .flat destination name arguments =>
      ([], .calling (session.prepareCall destination (.readGlobal name) arguments) rest phase false)
    | .nested destination name arguments =>
      ([], .calling (prepareNestedCall session destination name arguments) rest phase false)
  | .calling invocation rest phase fresh =>
    let (events, reached) := invocation.runPrefix table 1
    (events, match reached.finish? with
      | none => .calling reached rest phase fresh
      | some observed => match observed.completion with
        | .returned _ => .suite observed.residual rest phase
        | .raised error =>
          let (raised, heap) := recordFreshStop fresh observed.residual.heap error
          finishTrySuite { observed.residual with heap } (.raised raised) phase
        | .assertionError => finishTrySuite observed.residual .assertionError phase
        | .fault fault => finishTrySuite observed.residual (.executorFault fault) phase)

inductive VarNamesFailure where
  | unsupportedReceiver
  | unprofiled (ref : CodeRef)
  | code (error : Core.Closure.Dispatch.Failure)

/-- Test the checked tuple of an already resolved receiver. Namespace lookup
and assertion completion belong to the calling module runner. -/
def varNamesMembership (table : CodeTable) (value : Value)
    (needle : List UInt32) : Except VarNamesFailure Bool := do
  let .function function := value | throw .unsupportedReceiver
  let definition ← (Core.Closure.Dispatch.resolve table function.code).mapError .code
  let some names := definition.varnames | throw (.unprofiled function.code)
  return names.any (fun name => name.toList.map Char.val == needle)

/-- Inspect the code of the current module binding without calling it.
This profile uses the ordinary module namespace with no builtin fallback. -/
def checkVarNames (table : CodeTable) (session : Session) (receiver : String)
    (needle : List UInt32) : Except Completion Unit := do
  let some value := session.globals receiver | throw (.raised (.nameError receiver))
  let member ← (varNamesMembership table value needle).mapError fun
    | .unsupportedReceiver => .unsupportedVarNamesReceiver
    | .unprofiled ref => .unprofiledVarNames ref
    | .code error => .codeFault error
  unless member do throw .assertionError

/-- One live module lookup, followed by the same checked code-table read as a
linked metadata assertion. A missing metadata profile is not an empty tuple. -/
def checkCodeMetadata (table : CodeTable) (session : Session) (field : CodeMetadata)
    (receiver : String) (needle : List UInt32) : Except Completion Unit := do
  let some value := session.globals receiver | throw (.raised (.nameError receiver))
  let member ← (field.field.contains table value needle).mapError .codeMetadataFault
  unless member do throw .assertionError

/-- The ordinary namespace has no stock descriptor. Read the name and then
prepare the argument before classifying a present mask. -/
def boolIdentityCompletion {scope : Scope} (session : Session) (test : BoolIdentityTest scope) : Completion :=
  match session.globals "bool" with
  | none => .raised (.nameError "bool")
  | some callee =>
    match test.argument.mapM (evaluate session) with
    | .error error => error
    | .ok _ =>
      match callee with
      | .exceptionClass _ | .function _ => .scalarProfile
      | _ => .raised .notCallable

def evaluateTuple (session : Session) (items : List Core.Closure.GlobalTupleItem) :
    Except Core.Closure.Failure (List Core.Module.TupleDispatch.Element) :=
  let frame : Frame ⟨0, 0, 0⟩ := ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩
  Core.Closure.Executor.evalTupleContentsIn session.globals session.heap frame items

def residualWrites (plan : StarredResidual.Plan) (list : Value) : List (String × Value) :=
  let first := (plan.names.before.zip plan.first).map fun (name, value) => (name, Value.int value)
  let last := (plan.names.after.zip plan.last).map fun (name, value) => (name, Value.int value)
  first ++ (plan.names.starred, list) :: last

/-- Construct the list before any store, then hand off the ordered writes.
The closed tuple has no escaping reference; the fresh list always does. -/
def prepareResidualWith {H : Type} (ops : Core.Closure.Executor.Preparation H) (heap : H)
    (plan : StarredResidual.Plan) : EStateM.Result Core.Closure.Failure H (List (String × Value)) :=
  match Core.Closure.Executor.allocateFlatList ops heap (plan.residual.map Core.Module.TupleDispatch.Element.int) with
  | .ok list reached => .ok (residualWrites plan list) reached
  | .error failure reached => .error failure reached

def bindDictionary (session : Session) (name : String) (display : List Core.Module.Dictionary.Entry) : Session :=
  let (object, heap) := session.heap.materializeDictionary display
  { session.bindGlobal name (.dictionary object) with heap }

def operandFailure : Core.Closure.Failure → Completion
  | .defined error => .raised error
  | .danglingCell identity => .executorFault (.danglingCell identity)
  | .unsupportedTupleElement => .executorFault .unsupportedTupleElement
  | .unsupportedFloatOperand => .executorFault .unsupportedFloatOperand
  | .unsupportedDictionaryOperand => .executorFault .unsupportedDictionaryOperand
  | .unsupportedStockClassReceiver => .executorFault .unsupportedStockClassReceiver
  | .unsupportedClosureReceiver => .executorFault .unsupportedClosureReceiver
  | .invalidClosureTuple => .executorFault .invalidClosureTuple
  | .unsupportedEqualityOperands => .executorFault .unsupportedEqualityOperands
  | .unsupportedStockComparisonOperands => .executorFault .unsupportedStockComparisonOperands
  | .unsupportedAugmentedAssignment => .executorFault .unsupportedAugmentedAssignment
  | .unsupportedPreparedCall => .executorFault .unsupportedPreparedCall
  | .unsupportedExceptionContext => .executorFault .unsupportedExceptionContext
  | .unsupportedHandlerFilter => .executorFault .unsupportedHandlerFilter
  | .unsupportedStockAttributeStore => .executorFault .unsupportedStockAttributeStore
  | .unsupportedAssertionMessage => .executorFault .unsupportedAssertionMessage
  | .unsupportedCallable => .executorFault .unsupportedCallable
  | .unsupportedClass => .executorFault .unsupportedClass

def settleMembership {scope : Scope} (session : Session) (rest : List (Instruction scope)) :
    Except Core.Closure.Failure Unit → State scope
  | .ok () => .ready session rest
  | .error (.defined .assertionError) => .finished session .assertionError
  | .error failure => .finished session (operandFailure failure)

/-- Preserve the actual reached session. Check a returned singleton or
start a lazy message only after a successful call. -/
def isStarredListNone : Value → Bool
  | .none => true
  | _ => false

def settleChainedAssertion {scope : Scope} (stage : AssertionStage) (rest : List (Instruction scope))
    (observation : Core.Module.Functions.Observation) : State scope :=
  let reached := observation.residual
  match observation.completion with
  | .raised error => .finished reached (.raised error)
  | .fault error => .finished reached (.executorFault error)
  | .assertionError => .finished reached .assertionError
  | .returned value =>
    match stage, value with
    | .condition _, .bool true => .ready reached rest
    | .condition factory, .bool false => .callingAssertion (prepareAssertionMessage reached factory) .message rest
    | .condition _, _ => .finished reached .scalarProfile
    | .returnedNone, value =>
      if isStarredListNone value then .ready reached rest else .finished reached .assertionError
    | .orderingBoolean, .bool true => .ready reached rest
    | .orderingBoolean, .bool false => .finished reached .assertionError
    | .orderingBoolean, _ => .finished reached .scalarProfile
    | .indexResult saved, value => settleMembership reached rest (LinkedIndex.settle reached.heap saved value)
    | .instanceMembership key negated message, value =>
      settleMembership reached rest (ProxyMembership.runInstance reached.heap value key negated message)
    | .message, value =>
      match value.assertionArgument? reached.heap with
      | some instanceValue => .finished reached (.raised (.raisedInstance instanceValue))
      | none => .finished reached (.executorFault .unsupportedAssertionMessage)

/-- The assertion entry admits only live lists. The transient argument
vector has no published tuple identity. -/
def prepareStarredListAssertion (session : Session) (callee spread : String) : Except Completion Invocation :=
  prepareStarredCall session callee (.inl spread) (fun _ _ => .scalarProfile)

def positionalIntOperands (actuals : List Int) : List Core.Module.Functions.Operand :=
  actuals.map fun value => .literal (.int value)

/-- Keep the result of the existing call path for identity settlement. The
callee is not resolved when the checked statement is lowered. -/
def preparePositionalNoneAssertion (session : Session) (callee : String) (actuals : List Int) : Invocation :=
  session.prepareCall .discard (.readGlobal callee) (positionalIntOperands actuals)

def bindTuple (session : Session) (name : String) (items : List Core.Closure.GlobalTupleItem)
    (trackClosed : Bool := false) : Except Completion Session :=
  match evaluateTuple session items with
  | .ok contents =>
    let (value, heap) := session.heap.materializeModuleTuple items contents trackClosed
    .ok ({ session with heap := heap }.bindGlobal name value)
  | .error error => .error (operandFailure error)

def prepareTupleIdentityCall (session : Session) (destination : Core.Module.Functions.Destination)
    (name : String) (test : TupleIdentity.Test) : Except Completion Invocation := do
  let read name := (session.globals name).elim (.error (.raised (.nameError name))) (fun value => .ok value)
  let callee ← read name
  let answer ← test.evaluate session.heap (fun name => (read name).map some) .scalarProfile
  return session.prepareCall destination (.literal callee) [.literal (.bool answer)]

/-- The ordinary namespace has no stock tuple descriptor. A reached
literal still allocates before a present callee is rejected. -/
def tupleFromListDisplayCompletion (session : Session) (contents : List Core.Module.Value)
    (outer : Option (String × List Argument)) : Completion × Core.Module.ListHeap :=
  if let some (name, _) := outer then
    if (session.globals name).isNone then
      (.raised (.nameError name), session.lists)
    else reachedDisplay
  else reachedDisplay
where
  reachedDisplay :=
    let (result, reached) := Core.Module.TupleDispatch.constructFromListDisplay session.lists (tupleBinding session) contents
    let completion := match result with
      | .ok _ => .scalarProfile
      | .error error => (TupleChain.runtimeError? error).elim .scalarProfile .raised
    (completion, reached)

def readListItem (session : Session) (name : String) : Except Completion Core.Module.Value := do
  let some value := session.globals name | throw (.raised (.nameError name))
  let some scalar := scalar? value | throw .scalarProfile
  return scalar

def usesLiveList (display : ListDisplay.Display) (callee : Value) : Bool :=
  !display.negated && (match callee with
    | .stockIterator .iter => true
    | _ => false)

def advanceListDisplayCall {scope : Scope} (session : Session) (destination : Core.Module.Functions.Destination)
    (name : String) (display : ListDisplay.Display) (rest : List (Instruction scope)) : State scope :=
  match session.globals name with
  | none => .finished session (.raised (.nameError name))
  | some callee =>
    if usesLiveList display callee then
      let invocation := prepareNestedCallWith session destination [.flatListDisplay display.liveItems]
        fun slot body => .store slot (.literal callee) body
      .calling invocation rest
    else
      let (result, lists) := display.prepare (readListItem session) session.lists
      let reached := { session with lists }
      match result with
      | .error error => .finished reached error
      | .ok object =>
        if display.negated then
          .calling (reached.prepareCall destination (.literal callee) [.literal (.bool object.contents.isEmpty)]) rest
        else
          .finished reached (match callee with
            | .exceptionClass _ | .function _ => .scalarProfile
            | _ => .raised .notCallable)

def classStatementFailure : Core.Closure.Executor.ClassStatement.Stop → Completion
  | .rejected _ failure => operandFailure failure
  | .fault _ failure => .executorFault failure
  | .fuel _ => .scalarProfile

/-- The only destination write is the successful branch, after the hook's
reached globals have been replayed. Failure never rolls back hook writes. -/
def settleClassStatement {scope : Scope} (session : Session) (destination : String)
    (rest : List (Instruction scope)) :
    EStateM.Result Core.Closure.Executor.ClassStatement.Stop Heap Value → State scope
  | .ok value heap => .ready ((session.reached heap).bindGlobal destination value) rest
  | .error failure heap => .finished (session.reached heap) (classStatementFailure failure)

def afterCallbackPublication {scope : Scope} (session : Session) (name : String)
    (closure : Core.Closure.Function) (rest : List (Instruction scope)) : State scope :=
  match rest with
  | next :: tail => match SelectedCallback.Site.check? name next with
    | some site => .afterCallbackPublication session closure site tail
    | none => .ready session rest
  | [] => .ready session []

/-- Publication alone supplies the initial witness. Only an adjacent
bounded site can consume it. -/
def afterPublishedClosure {scope : Scope} (updated : Session) (name : String) (closure : Core.Closure.Function)
    (rest : List (Instruction scope)) : State scope :=
  match rest with
  | next :: tail => match AdjacentTupleSite.check? name next with
    | some site => .afterPublication updated closure site tail
    | none => afterCallbackPublication updated name closure rest
  | [] => .ready updated []

@[inline] def afterPublication {scope : Scope} (updated : Session) (name : String) (function : TopFunction)
    (rest : List (Instruction scope)) : State scope :=
  match rest with
  | next :: tail => match AdjacentTupleSite.check? name next with
    | some site => .afterPublication updated function.closure site tail
    | none => afterCallbackPublication updated name function.closure rest
  | [] => .ready updated []

/-- A successful direct site can hand the same descriptor to the next
bounded direct site. No new protected body or unrelated statement inherits it. -/
def afterDirectPublication {scope : Scope} (reached : Session) (name : String)
    (closure : Core.Closure.Function) (rest : List (Instruction scope)) : State scope :=
  match AdjacentTupleSite.nextDirect? name rest with
  | some (site, tail) => .afterPublication reached closure site tail
  | none => afterCallbackPublication reached name closure rest

def afterSettledTuple {scope : Scope} (reached : Session) (selected : SelectedTupleEquality.Selected)
    (observed : SelectedTupleEquality.Observation) (rest : List (Instruction scope)) : State scope :=
  if observed.retainsPublication then afterDirectPublication reached selected.site.inner selected.closure rest
  else .ready reached rest

def SelectedTupleEquality.projectCompletion (session : Session) (observed : SelectedTupleEquality.Observation) :
    Session × Option Completion :=
  (session.reached observed.heap,
  match observed.completion with
  | .ok () => some .normal
  | .error (.raised error) => some (.raised error)
  | .error (.executorFault fault) => some (.executorFault fault)
  | .error (.publicationFault fault) => some (.codeFault fault)
  | .error .unsupported => some .scalarProfile
  | .error .cutoff => none)

def resumeTry {scope : Scope} (residual : TryState scope) (rest : List (Instruction scope)) : State scope :=
  match residual with
  | .done session .normal => .ready session rest
  | .done session failure => .finished session failure
  | current => .trying current rest

def settleSelected {scope : Scope} (call : SelectedTupleEquality.Progress) (target : SelectedTarget scope)
    (rest : List (Instruction scope)) : State scope :=
  let suspended := State.selectedTupleCall call target rest
  match call.observation? with
  | none => suspended
  | some observed =>
    match SelectedTupleEquality.projectCompletion call.session observed with
    | (_, none) => suspended
    | (reached, some completion) =>
      match target, completion with
      | .direct, .normal => afterSettledTuple reached call.selected observed rest
      | .direct, failure => .finished reached failure
      | .protectedBody steps phase, .normal => .trying (.suite reached steps phase) rest
      | .protectedBody _ phase, failure => resumeTry (finishTrySuite reached failure phase) rest

def activatePublication {scope : Scope} (table : CodeTable) (finite : Option Core.Closure.Finite.Executor.CodeRows)
    (session : Session) (closure : Core.Closure.Function) (candidate : AdjacentTupleSite scope)
    (rest : List (Instruction scope)) : State scope :=
  if candidate.enterTry then .afterPublication session closure { candidate with enterTry := false } rest
  else
    match SelectedTupleEquality.select (SelectedTupleEquality.ordinaryLookup session) table [closure] candidate.site with
    | .ok selected => .selectedTupleCall (.start session selected finite) candidate.target rest
    | .error stop =>
      if candidate.site.keywordActuals.isSome then
        let (reached, completion) := SelectedTupleEquality.projectCompletion session
          (SelectedTupleEquality.SelectionFailure session.heap stop)
        .finished reached (completion.getD .scalarProfile)
      else
        -- Use exactly the original fallback with the same reached session.
        let call := prepareNestedCall session candidate.destination candidate.site.outer candidate.arguments
        match candidate.target with
        | .direct => .calling call rest
        | .protectedBody steps phase => .trying (.calling call steps phase false) rest

def activateCallback {scope : Scope} (table : CodeTable)
    (rows : Option Core.Closure.Finite.Executor.CodeRows) (session : Session) (closure : Core.Closure.Function) (site : SelectedCallback.Site)
    (rest : List (Instruction scope)) : State scope :=
  let lookup := SelectedTupleEquality.ordinaryLookup session
  match lookup site.outer with
  | .ok (.assertRaisesHelper diagnostic) =>
    match SelectedCallback.select lookup table closure site diagnostic with
    | .ok selected => .selectedCallback session selected (selected.start session.heap rows) rest
    | .error stop =>
      let observed := SelectedTupleEquality.SelectionFailure session.heap stop
      let (reached, completion) := SelectedTupleEquality.projectCompletion session observed
      .finished reached (completion.getD .scalarProfile)
  | _ => .calling (session.prepareCall .discard (.readGlobal site.outer)
      (.readGlobal site.expected :: .readGlobal site.callback :: site.actuals)) rest

def settleCallback {scope : Scope} (session : Session) (selected : SelectedCallback.Selected)
    (active : SelectedTupleEquality.Active) (rest : List (Instruction scope)) : State scope :=
  let reached := session.reached
  match active.project with
  | .finished heap result =>
    match selected.settle heap result with
    | .ok _ heap =>
      if selected.retainsPublication session.globals active.project then
        afterDirectPublication (reached heap) selected.callback selected.closure rest
      else .ready (reached heap) rest
    | .error failure heap => .finished (reached heap) (operandFailure failure)
  | .faulted heap _ fault => .finished (reached heap) (.executorFault fault)
  | _ => .selectedCallback session selected active rest

open Core.Closure.Executor in
def runIdentityListAssertion (table : CodeTable) (session : Session)
    (plan : IdentityList.Assertion) : EStateM.Result Core.Closure.Failure Heap Unit :=
  (do
    let source ← IdentityList.prepareSource .ordinary session.globals plan.source
    IdentityList.check .ordinary session.globals table plan.expected source) session.heap

open Core.Closure.Executor in
def runIdentityListCall (table : CodeTable) (session : Session) (plan : IdentityList.EqualityCall) :
    EStateM.Result Core.Closure.Failure Heap Value :=
  let read name := IdentityList.prepareSource .ordinary session.globals (.named name)
  let run : EStateM Core.Closure.Failure Heap Value := do
    let (callee, left, right) ← plan.prepare .ordinary session.globals table read some id
    readHeap .ordinary fun heap => IdentityList.EqualityCall.invoke heap callee left right
  run session.heap

open Core.Closure.Executor in
/-- After the consumer lookup (if any), resolve the exact linked lambda
before reading its keyword actuals. Feed the checked fresh dictionary to
the existing single-slot frame binder. -/
def prepareKeywordCollector (table : CodeTable) (session : Session) (fn : TopFunction)
    (inputs : List (String × Core.Module.Dictionary.Argument))
    (read : Heap → String → Except Core.Closure.Failure Value) :
    EStateM.Result Core.Closure.Failure Heap Invocation :=
  let valid := match Core.Closure.Dispatch.resolve table fn.ref with
    | .ok row =>
      !row.collectPositionals && row.savedPositionals.isNone &&
        (match row.parameters.slots, row.body with
         | [.local parameter], .ret (.read (.local result)) => parameter == result
         | _, _ => false)
    | .error _ => false
  if valid then
    match Core.Closure.Executor.KeywordCollector.prepareWith .ordinary read inputs session.heap with
    | .error error reached => .error error reached
    | .ok object reached =>
      .ok ({ session with heap := reached }.prepareCall .discard (.literal fn.value)
        [.literal (.dictionary object)]) reached
  else .error .unsupportedPreparedCall session.heap

open Core.Closure.Executor in
def runKeywordCollector {scope : Scope} (table : CodeTable) (session : Session)
    (consumer : KeywordCollector.Consumer) (fn : TopFunction)
    (inputs : List (String × Core.Module.Dictionary.Argument)) (rest : List (Instruction scope)) :
    List Event × State scope := Id.run do
  let read := fun name => (session.globals name).elim (.error (.defined (.nameError name))) Except.ok
  let outer : Except Core.Closure.Failure (Option Value) := match consumer with
    | .bind _ => .ok none
    | .call name _ => (read name).map some
  let saved ← match outer with
    | .ok value => pure value
    | .error error => return ([], .finished session (operandFailure error))
  match prepareKeywordCollector table session fn inputs (fun _ => read) with
  | .error error heap => return ([], .finished { session with heap } (operandFailure error))
  | .ok invocation _ =>
    let (events, reached) := invocation.runPrefix table 8
    match reached.state with
    | .finished heap (.ok value@(.dictionary _)) =>
      let residual := { session with heap }
      match consumer, saved with
      | .bind name, none => return (events, .ready (residual.bindGlobal name value) rest)
      | .call _ display, some target =>
        let (expected, after) := heap.materializeDictionary display
        let final := { session with heap := after }
        match IdentityList.EqualityCall.invoke after target value (.dictionary expected) with
        | .ok _ => return (events, .ready final rest)
        | .error error => return (events, .finished final (operandFailure error))
      | _, _ => return (events, .finished residual (operandFailure .unsupportedPreparedCall))
    | .finished heap (.error error) => return (events, .finished { session with heap } (.raised error))
    | .faulted heap _ fault => return (events, .finished { session with heap } (.executorFault fault))
    | .finished heap (.ok _) | .running heap .. | .delivering heap .. | .receiving heap .. =>
      return (events, .finished { session with heap } (operandFailure .unsupportedPreparedCall))

open Core.Closure.Executor in
/-- Bind already merged actuals against the selected function's immutable
defaults, then enter through the existing frame binder. -/
def bindFixedKeywordCollector (table : CodeTable) (session : Session) (selected : Value)
    (actuals : Core.Closure.Call.FixedKeywordCollector.Actuals) : Except Core.Closure.Failure Invocation := do
  let .function fn := selected | throw (if selected.scalar?.isSome then .defined .notCallable else .unsupportedPreparedCall)
  let .ok row := Core.Closure.Dispatch.resolve table fn.code | throw .unsupportedPreparedCall
  let some signature := row.keywordCollector | throw .unsupportedPreparedCall
  -- The separate collector route for positional actuals never owns these slots.
  unless fn.code.layout.owned == 0 && fn.code.layout.captures == 0 && !row.collectPositionals &&
      row.savedPositionals.isNone && row.parameters.slots.all (fun | .local _ => true | _ => false) &&
      row.parameters.slots.length == signature.fixed.length + signature.keywordOnly.length +
        (if signature.collectPositionals then 1 else 0) + (if signature.collectKeywords then 1 else 0) do
    throw .unsupportedPreparedCall
  let (arguments, reached) ← match Core.Closure.Executor.KeywordCollector.prepareFixedWith .ordinary
        session.heap signature actuals with
    | .ok values heap => pure (values, heap)
    | .error failure _ => throw failure
  let resultSlot : Slot ⟨1, 0, 0⟩ := .local 0
  let caller : Core.Closure.Call.Saved Continuation :=
    ⟨⟨1, 0, 0⟩, ⟨fun _ => none, Fin.elim0, Fin.elim0⟩,
      some (.store resultSlot, .ret (.read resultSlot))⟩
  let entered ← Core.Closure.Call.enter fn row.parameters arguments reached caller []
  return session.invocation .discard (enter ⟨fn.code.layout, row, entered⟩)

def fixedKeywordQualifiedName (table : CodeTable) (heap : Heap) (selected : Option Value) : Option String := do
  let some (.function fn) := selected | none
  let row ← (Core.Closure.Dispatch.resolve table fn.code).toOption
  let signature ← row.keywordCollector
  let qualifier ← (heap.keywordOwners.findSome? fun (code, owner) => if code = fn.code then some owner else none).join
  return qualifier ++ signature.name

open Core.Closure.Executor in
def prepareFixedKeywordCollector (table : CodeTable) (session : Session) (selected : Option Value)
    (inputs : Core.Closure.Call.KeywordSpread.Inputs) (read : String → Except Core.Closure.Failure Value) :
    EStateM.Result Core.Closure.Failure Heap Invocation :=
  match KeywordSpread.prepare read (fixedKeywordQualifiedName table session.heap selected) inputs session.heap with
  | .error error heap => .error error heap
  | .ok actuals heap => withHeap heap do
    let some target := selected | throw .unsupportedPreparedCall
    bindFixedKeywordCollector table { session with heap } target actuals

open Core.Closure.Executor in
def mappingIndexValues (heap : Heap) (receiver : Value) (site : FixedKeywordCollector.Indexed) :
    Except Core.Closure.Failure (Value × Value × Heap) := do
  let left ← readItemIndex heap receiver (.int site.index)
  match site.expected with
  | .atom value => return (left, Value.ofTupleElement value, heap)
  | .tuple [] => return (left, .tuple [], heap)
  | .tuple (first :: rest) =>
    let (right, reached) := heap.saveTupleOrigin first rest
    return (left, .tupleObject right, reached)
  | .dictionary display =>
    let (right, reached) := heap.materializeDictionary display
    return (left, .dictionary right, reached)

open Core.Closure.Executor in
def invokeMappingIndexEquality (heap : Heap) (callee left right : Value) (expected : FixedKeywordCollector.Expected) :
    Except Core.Closure.Failure Value :=
  match callee, expected with
  | .assertEqualHelper, .tuple _ => Core.Closure.TupleEquality.assertFlat heap left right
  | _, _ => IdentityList.EqualityCall.invoke heap callee left right

def readModuleValue (session : Session) (name : String) : Except Core.Closure.Failure Value :=
  (session.heap.lookupGlobal session.globals name).elim (.error (.defined (.nameError name))) .ok

def decorationFailure : DecoratedDefinition.Stop → Completion
  | .preparation failure => operandFailure failure
  | .construction failure => .codeFault failure
  | .raised error => .raised error
  | .fault fault => .executorFault fault
  | .fuel => .scalarProfile

def finishDecoration {scope : Scope} (session : Session) (name : String) (rest : List (Instruction scope)) :
    EStateM.Result DecoratedDefinition.Stop DecoratedDefinition.Reached Value → List Event × State scope
  | .ok value reached =>
    let residual := session.reached reached.heap
    (reached.events, .ready (residual.bindGlobal name value) rest)
  | .error failure reached =>
    let residual := session.reached reached.heap
    (reached.events, .finished residual (decorationFailure failure))

def runDecoration {scope : Scope} (table : CodeTable) (runner : DecoratedDefinition.Runner)
    (session : Session) (name : String) (target : TopFunction)
    (decorators : List DecoratedDefinition.Operand) (rest : List (Instruction scope))
    (retainModule : Bool := false) : List Event × State scope :=
  let lookup := if retainModule then some fun heap => ({ session with heap }).readModuleName else none
  finishDecoration session name rest (DecoratedDefinition.run table runner session 128 target decorators
    (fun heap key => (readModuleValue { session with heap } key).map some) lookup)

def runClassSuiteInstance {scope : Scope} (runner : DecoratedDefinition.Runner) (session : Session)
    (plan : ClassSuiteInstance.Plan) (rest : List (Instruction scope)) : List Event × State scope :=
  finishDecoration session plan.name rest (ClassSuiteInstance.run runner session 128
    (fun heap => ({ session with heap }).readLiveName) plan)

def finishDescriptor {scope : Scope} (session : Session) (rest : List (Instruction scope)) :
    EStateM.Result DecoratedDefinition.Stop DecoratedDefinition.Reached Unit → List Event × State scope
  | .ok _ reached => (reached.events, .ready (session.reached reached.heap) rest)
  | .error failure reached =>
    (reached.events, .finished (session.reached reached.heap) (decorationFailure failure))

/-- The only start state produced by `Session.prepareCall` is a fresh
private caller and an empty stack. Its invocation uses the finite heap and
code rows for every executor step. -/
def finiteDecorationRunner (rows : Core.Closure.Finite.Executor.CodeRows) : DecoratedDefinition.Runner :=
  fun invocation fuel => match invocation.state with
    | .running heap frame body [] =>
      let (events, reached) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
        invocation.classBuilder fuel (.running ⟨SelectedTupleEquality.finiteHeap heap, frame⟩ body [])
      (events, reached.project)
    | state => ([], state)

open Core.Closure.Executor in
def invokeCollectorEquality (heap : Heap) (helper actual : Value)
    (expected : List Core.Module.TupleDispatch.Element) : Except Core.Closure.Failure Value := do
  let literal := Value.tuple expected
  if let .assertEqualHelper := helper then
    match ← Core.Closure.TupleEquality.compareNested heap actual literal with
    | .equal => return .none
    | .unequal .. | .nestedUnequal .. =>
      let .tupleObject object := actual | throw .unsupportedEqualityOperands
      throw (.defined (.raisedInstance (.assertionTuplePair object expected)))
  else IdentityList.EqualityCall.invoke heap helper actual literal

open Core.Closure.Executor in
def runFixedKeywordCollector {scope : Scope} (table : CodeTable) (session : Session)
    (site : FixedKeywordCollector.CallSite) (rest : List (Instruction scope)) : List Event × State scope :=
  let prepared := do
    let outer ← match site.target with
      | .store _ | .assertNone => pure none
      | .check helper expected => (readModuleValue session helper).map (fun value => some (value, expected))
    let target ← readModuleValue session site.callee
    return (outer, target)
  match prepared with
  | .error failure => ([], .finished session (operandFailure failure))
  | .ok (outer, target) => match prepareFixedKeywordCollector table session (some target) site.inputs (readModuleValue session) with
    | .error failure heap => ([], .finished { session with heap } (operandFailure failure))
    | .ok invocation _ =>
      let (events, reached) := invocation.runPrefix table 8
      let events := .enter target :: events
      match reached.state with
      | .finished heap (.ok result) =>
        let session := { session with heap }
        match site.target, outer with
        | .store destination, _ => (events, .ready (session.bindGlobal destination result) rest)
        | .assertNone, _ =>
          (events, if isStarredListNone result then .ready session rest else .finished session .assertionError)
        | .check .., some (helper, expected) =>
          match invokeCollectorEquality heap helper result expected with
          | .ok _ => (events, .ready session rest)
          | .error failure => (events, .finished session (operandFailure failure))
        | .check .., none => (events, .finished session (operandFailure .unsupportedPreparedCall))
      | .finished heap (.error error) => (events, .finished { session with heap } (.raised error))
      | .faulted heap _ fault => (events, .finished { session with heap } (.executorFault fault))
      | .running heap .. | .delivering heap .. | .receiving heap .. =>
        (events, .finished { session with heap } (operandFailure .unsupportedPreparedCall))

open Core.Closure.Executor in
def checkMappingTupleIndex {scope : Scope} (session : Session) (site : FixedKeywordCollector.Indexed)
    (rest : List (Instruction scope)) : State scope :=
  let prepared := do
    let callee ← readModuleValue session site.callee
    let receiver ← readModuleValue session site.receiver
    let (left, right, heap) ← mappingIndexValues session.heap receiver site
    return (callee, left, right, heap)
  match prepared with
  | .error failure => .finished session (operandFailure failure)
  | .ok (callee, left, right, heap) =>
    match invokeMappingIndexEquality heap callee left right site.expected with
    | .ok _ => .ready { session with heap } rest
    | .error failure => .finished { session with heap } (operandFailure failure)

def settleModuleCall {scope : Scope} (reached : Invocation) (rest : List (Instruction scope))
    (pending : State scope) : State scope :=
  match reached.finish? with
  | none => pending
  | some observation => match observation.completion with
    | .returned _ => .ready observation.residual rest
    | .raised error => .finished observation.residual (.raised error)
    | .assertionError => .finished observation.residual .assertionError
    | .fault fault => .finished observation.residual (.executorFault fault)

def prepareClassCellCall {scope : Scope} (session : Session) (site : ClassCell.Site scope) :
    EStateM.Result Core.Closure.Failure Heap Invocation :=
  match (session.readLiveName site.callee).bind (ClassCell.owner session.heap) with
  | .error failure => .error failure session.heap
  | .ok cls =>
    match Core.Closure.Executor.callLinkedClass .ordinary session.heap cls 0 with
    | .error failure heap => .error failure heap
    | .ok value heap =>
      match Core.Closure.Class.readAttribute heap value site.method with
      | .error failure => .error failure heap
      | .ok callee => .ok (({session with heap}).prepareCall .discard (.literal callee) []) heap

def beginClassCellCall {scope : Scope} (session : Session) (site : ClassCell.Site scope)
    (start : Invocation → State scope) : State scope :=
  match prepareClassCellCall session site with
  | .error failure heap => .finished (session.reached heap) (operandFailure failure)
  | .ok invocation _ => start invocation

/-- Evaluate operands against the reached module namespace, then use the
ordinary linked binder on the selected real function and its exact inputs. -/
def prepareLinkedOrder {scope : Scope} (session : Session) (plan : LinkedOrder.Plan scope) :
    EStateM.Result Core.Closure.Failure Heap (String × Invocation) :=
  match LinkedOrder.prepare (fun heap => ({session with heap}).readLiveName) plan session.heap with
  | .error failure heap => .error failure heap
  | .ok selected heap =>
    .ok (selected.method, ({session with heap}).prepareCall .discard (.literal (.function selected.function))
      [.literal (.linkedInstance selected.receiver), .literal (.linkedInstance selected.argument)]) heap

def beginLinkedOrder {scope : Scope} (session : Session) (plan : LinkedOrder.Plan scope)
    (start : Invocation → AssertionStage → State scope) : State scope :=
  match prepareLinkedOrder session plan with
  | .error failure heap => .finished (session.reached heap) (operandFailure failure)
  | .ok (_, invocation) _ => start invocation .orderingBoolean

def prepareLinkedIndex {scope : Scope} (session : Session) (plan : LinkedIndex.Plan scope) :
    EStateM.Result Core.Closure.Failure Heap (LinkedIndex.Saved × Invocation) :=
  match LinkedIndex.prepare (fun heap => ({session with heap}).readLiveName) plan session.heap with
  | .error failure heap => .error failure heap
  | .ok selected heap =>
    .ok (selected.saved, ({session with heap}).prepareCall .discard (.literal (.function selected.function))
      [.literal (.linkedInstance selected.receiver)]) heap

def beginLinkedIndex {scope : Scope} (session : Session) (plan : LinkedIndex.Plan scope)
    (start : Invocation → AssertionStage → State scope) : State scope :=
  match prepareLinkedIndex session plan with
  | .error failure heap => .finished (session.reached heap) (operandFailure failure)
  | .ok (saved, invocation) _ => start invocation (.indexResult saved)

def evalLiveActual (session : Session) : LinkedDescriptor.LiveActual → Except Core.Closure.Failure Core.Closure.Value
  | .value (.literal atom) => .ok (Core.Closure.Value.ofTupleElement atom)
  | .value (.global name) => session.readLiveName name
  | .value (.read (.local i)) | .value (.read (.owned i)) | .value (.read (.capture i)) => Fin.elim0 i
  | .field name member => do
    let receiver ← session.readLiveName name
    LinkedDescriptor.readCallField session.heap receiver member

/-- Save the reached callee, then save the reached actuals exactly once in
source order. This profile has no effectful getter or nested call. A failed
lookup or selection cannot reach the ordinary binder. -/
def prepareLiveCall (session : Session) (destination : Core.Module.Functions.Destination)
    (name : String) (actuals : List LinkedDescriptor.LiveActual) : Except Core.Closure.Failure Invocation := do
  let callee ← session.readLiveName name
  let values ← actuals.mapM (evalLiveActual session)
  return session.prepareCall destination (.literal callee) (values.map .literal)

def prepareLivePair (session : Session) (destination : Core.Module.Functions.Destination)
    (name left right : String) : Except Core.Closure.Failure Invocation :=
  prepareLiveCall session destination name [.value (.global left), .value (.global right)]

def beginConstructMembership {scope : Scope} (session : Session) (plan : ProxyMembership.OwnTest scope)
    (rest : List (Instruction scope)) (start : Invocation → AssertionStage → State scope) : State scope :=
  match (session.readLiveName plan.receiver).bind (ProxyMembership.constructor session.heap) with
  | .error failure => settleMembership session rest (.error failure)
  | .ok callee => start (session.prepareCall .discard (.literal callee) [])
      (.instanceMembership plan.key plan.negated plan.message)

def advance {scope : Scope} (table : CodeTable) : State scope → List Event × State scope
  | .finished session completion => ([], .finished session completion)
  | .ready session [] => ([], .finished session .normal)
  | .afterPublication session closure candidate rest =>
    ([], activatePublication table none session closure candidate rest)
  | .selectedTupleCall call target rest =>
    let (events, reached) := call.advance table
    (events, settleSelected reached target rest)
  | .afterCallbackPublication session closure site rest =>
    ([], activateCallback table none session closure site rest)
  | .selectedCallback session selected active rest =>
    let (events, reached) := active.advance table session
    (events, settleCallback session selected reached rest)
  | .ready session (instruction :: rest) =>
    match instruction with
    | .classSuiteInstance plan => runClassSuiteInstance (DecoratedDefinition.ordinaryRunner table) session plan rest
    | .descriptorStore plan => finishDescriptor session rest
        (LinkedDescriptor.runStore (DecoratedDefinition.ordinaryRunner table) session 128 plan)
    | .descriptorSet plan allowPlain => finishDescriptor session rest
        (LinkedDescriptor.runSet (DecoratedDefinition.ordinaryRunner table) session 128 plan allowPlain)
    | .classFieldStore plan => finishDescriptor session rest
        (LinkedDescriptor.runClassFieldStore (DecoratedDefinition.ordinaryRunner table) session 128 plan)
    | .descriptorFieldComparison plan => finishDescriptor session rest
        (LinkedDescriptor.runFieldComparison (DecoratedDefinition.ordinaryRunner table) session 128 plan)
    | .descriptorAssertRead plan => finishDescriptor session rest
        (LinkedDescriptor.runAssertRead (DecoratedDefinition.ordinaryRunner table) session 128 plan)
    | .classCellBody body =>
      ([], match ClassCell.install session.classBuilder session.globals session.heap body with
        | .error failure heap => .finished (session.reached heap) (operandFailure failure)
        | .ok cls heap => .ready ((session.reached heap).bindGlobal body.name cls) rest)
    | .callClassCell site => ([], beginClassCellCall session site fun invocation => .calling invocation rest)
    | .methodFreevars test =>
      ([], match MethodFreevars.run table session.heap session.readLiveName test with
        | .ok () => .ready session rest
        | .error .assertion => .finished session .assertionError
        | .error (.receiver failure) => .finished session (operandFailure failure)
        | .error (.metadata failure) => .finished session (.codeMetadataFault failure))
    | .functionAttributeStore plan =>
      ([], match FunctionAttributeStore.run session.heap session.readLiveName plan with
        | .ok heap => .ready (session.reached heap) rest
        | .error failure => .finished session (operandFailure failure))
    | .localImport body | .classBody body | .liveModuleLoop body =>
      ([], .calling (prepareNativeModuleBody session body) rest)
    | .preparedClass plan =>
      let (events, result) := Core.Closure.Executor.ClassStatement.run table session.globals session.classBuilder
        plan Core.Closure.Executor.ClassStatement.hookFuel session.heap
      (events, settleClassStatement session plan.destination rest result)
    | .scalar action => ([], match scalarStep session action with
      | .ok reached => .ready reached rest
      | .error error => .finished session error)
    | .tupleFor progress =>
      let (reached, outcome) := Core.Control.BoundedFor.advance (tupleForOps scope) session progress
      ([], match outcome with
        | .ok none => .ready reached rest
        | .ok (some next) => .ready reached (.tupleFor next :: rest)
        | .error error => .finished reached error)
    | .augAssign name op right trackTuple => ([], .calling (prepareAugmentedAssignment session name op right trackTuple) rest)
    | .truthRaise plan => ([], match TruthRaise.run session.heap (readModuleValue session) plan with
      | .ok () => .ready session rest
      | .error failure => .finished session (operandFailure failure))
    | .deleteGlobal name => ([], match session.deleteGlobal name with
      | .ok reached => .ready reached rest
      | .error error => .finished session (.raised error))
    | .bindLiveName destination source => ([], match session.readLiveName source with
      | .ok value => .ready (session.bindGlobal destination value) rest
      | .error failure => .finished session (operandFailure failure))
    | .checkDoc plan => ([], match LiteralDoc.run session.heap session.readLiveName plan with
      | .ok () => .ready session rest
      | .error failure => .finished session (operandFailure failure))
    | .functionModule plan => ([], match FunctionModule.run session.heap (readModuleValue session) plan with
      | .ok none => .ready session rest
      | .ok (some (name, value)) => .ready (session.bindGlobal name value) rest
      | .error failure => .finished session (operandFailure failure))
    | .ownMembership test => ([], settleMembership session rest
      (ProxyMembership.runNamed session.heap session.readLiveName test))
    | .linkedOrder plan => ([], beginLinkedOrder session plan
        fun invocation stage => .callingAssertion invocation stage rest)
    | .linkedIndex plan => ([], beginLinkedIndex session plan
        (fun invocation stage => .callingAssertion invocation stage rest))
    | .constructMembership test => ([], beginConstructMembership session test rest
      (fun call stage => .callingAssertion call stage rest))
    | .proxyMembership test => ([], match ProxyMembership.test session.heap (readModuleValue session) test with
      | .ok true => .ready session rest
      | .ok false => .finished session .assertionError
      | .error failure => .finished session (operandFailure failure))
    | .exceptionalTry plan =>
      let outcome := runExceptionalTry session plan
      ([], match outcome.completion with
        | .ok () => .ready outcome.reached rest
        | .error error => .finished outcome.reached error)
    | .tryCalls plan =>
      ([], .trying (.suite session plan.body (.body plan.handlers plan.otherwise plan.cleanup)) rest)
    | .bindIdentityGenerator name stop => ([], .calling (prepareIdentityGeneratorBinding session name stop) rest)
    | .assertIdentityList plan => ([], match runIdentityListAssertion table session plan with
      | .ok () heap => .ready (session.reached heap) rest
      | .error failure heap => .finished (session.reached heap) (operandFailure failure))
    | .callIdentityList plan => ([], match runIdentityListCall table session plan with
      | .ok _ heap => .ready (session.reached heap) rest
      | .error failure heap => .finished (session.reached heap) (operandFailure failure))
    | .callKeywordCollector consumer fn inputs => runKeywordCollector table session consumer fn inputs rest
    | .callFixedKeywordCollector site => runFixedKeywordCollector table session site rest
    | .checkMappingTupleIndex site => ([], checkMappingTupleIndex session site rest)
    | .bindText name value => ([], .ready (session.bindGlobal name (.text value)) rest)
    | .bindDictionary name display => ([], .ready (bindDictionary session name display) rest)
    | .textAssertion plan => ([], .calling (prepareTextAssertion session plan) rest)
    | .sequenceUnpack plan => ([], .calling (prepareUnpack session plan) rest)
    | .itemMutation operation => ([], .calling (prepareItemMutation session operation) rest)
    | .evaluateList action => ([], .calling (prepareModuleEvaluation session action) rest)
    | .starredResidual plan => ([], match prepareResidualWith .ordinary session.heap plan with
      | .ok writes heap => .ready (writes.foldl (fun reached (name, value) => reached.bindGlobal name value)
          { session with heap }) rest
      | .error fault heap => .finished { session with heap } (operandFailure fault))
    | .sequenceRead destination read => ([], .calling (prepareSequenceRead session destination read) rest)
    | .bindComputedDictionary name items =>
      ([], .calling (prepareComputedDictionary session name items) rest)
    | .readDictionary name test => ([], match Core.Closure.evalDictionaryGet session.heap session.globals test with
      | .ok value => .ready (session.bindGlobal name value) rest
      | .error error => .finished session (operandFailure error))
    | .clearDictionary destination call =>
      match Core.Closure.clearDictionary session.heap (fun name => (session.globals name).map Value.dictionaryRead) call with
      | .ok heap =>
        let reached := { session with heap }
        let bound := destination.elim reached fun name => reached.bindGlobal name .none
        ([.complete (.ok .none)], .ready bound rest)
      | .error error =>
        let events := match error with
          | .clearArity actual => [.complete (.error (.positionalArity 0 actual))]
          | _ => []
        (events, .finished session (operandFailure (Core.Closure.dictionaryFailure error)))
    | .bindTuple name items trackClosed => ([], match bindTuple session name items trackClosed with
      | .ok updated => .ready updated rest
      | .error error => .finished session error)
    | .assertNot operand => ([], assertOperand session operand false rest)
    | .assertIntegerBuiltin test => ([], .finished session (match session.globals test.argument.name with
      | none => .raised (.nameError test.argument.name)
      | some (.exceptionClass _) | some (.function _) => .scalarProfile
      | some _ => .raised .notCallable))
    | .assertBoolIdentity test => ([], .finished session (boolIdentityCompletion session test))
    | .assertListConstruction _ => ([], .finished session (match session.globals "list" with
      | none => .raised (.nameError "list")
      | some (.exceptionClass _) | some (.function _) => .scalarProfile
      | some _ => .raised .notCallable))
    | .assertTupleChain test => ([], match checkTupleChain session test with
      | .ok () => .ready session rest
      | .error error => .finished session error)
    | .listIdentityGuard guard => ([], match guard.execute session.globals raiseValue raiseText? session.heap with
      | .ok () reached => .ready { session with heap := reached } rest
      | .error failure reached => .finished { session with heap := reached } (operandFailure failure))
    | .textSliceGuard test => ([], match checkTextSliceGuard session test with
      | .ok () => .ready session rest
      | .error error => .finished session error)
    | .keywordTuple site =>
      let stop := site.unselectedKeyword (SelectedTupleEquality.ordinaryLookup session)
      let (reached, completion) := SelectedTupleEquality.projectCompletion session
        (SelectedTupleEquality.SelectionFailure session.heap stop)
      ([], .finished reached (completion.getD .scalarProfile))
    | .assertVarNames receiver needle => ([], match checkVarNames table session receiver needle with
      | .ok () => .ready session rest
      | .error completion => .finished session completion)
    | .assertCodeMetadata field receiver needle => ([], match checkCodeMetadata table session field receiver needle with
      | .ok () => .ready session rest
      | .error completion => .finished session completion)
    | .publishGenerator name definition => ([], .ready (session.bindGlobal name (.generatorFunction definition)) rest)
    | .publishKeywordCollector name function => ([], match session.publish table name function with
      | .ok updated =>
        let qualifier := Core.Closure.Executor.KeywordSpread.definitionPrefix
          (session.heap.lookupGlobal session.globals "__name__")
        let heap := Core.Closure.Executor.KeywordSpread.recordOwner updated.heap function.ref qualifier
        .ready { updated with heap } rest
      | .error fault => .finished session (.codeFault fault))
    | .decorate name target decorators =>
      runDecoration table (DecoratedDefinition.ordinaryRunner table) session name target decorators rest
    | .decorateFunctionModule name target decorators =>
      runDecoration table (DecoratedDefinition.ordinaryRunner table) session name target decorators rest true
    | .publishFunctionModule name function => ([],
      match Core.Closure.Dispatch.resolve table function.ref with
      | .error fault => .finished session (.codeFault fault)
      | .ok _ => match session.readModuleName with
        | .error failure => .finished session (operandFailure failure)
        | .ok saved =>
          let (closure, heap) := Core.Closure.FunctionModule.capture session.heap function.closure saved
          afterPublishedClosure ({ session with heap }.bindGlobal name (.function closure)) name closure rest)
    | .publishDoc name function doc => ([], match Core.Closure.Dispatch.resolve table function.ref with
      | .error error => .finished session (.codeFault error)
      | .ok _ =>
        let (fn, heap) := LiteralDoc.capture session.heap function.closure doc
        afterPublishedClosure ((session.reached heap).bindGlobal name (.function fn)) name fn rest)
    | .publishOwnAttributes name function => ([], match Core.Closure.Dispatch.resolve table function.ref with
        | .error error => .finished session (.codeFault error)
        | .ok _ =>
          let (fn, heap) := Core.Closure.FunctionAttributes.create session.heap function.closure
          .ready ((session.reached heap).bindGlobal name (.function fn)) rest)
    | .publish name function => ([], match session.publish table name function with
      | .ok updated => afterPublication updated name function rest
      | .error fault => .finished session (.codeFault fault))
    | .callModuleResult name callee =>
      ([], .calling (session.prepareCall (.bindGlobal name) (.readGlobal callee) []) rest)
    | .call destination name arguments => ([], .calling (session.prepareCall destination (.readGlobal name) arguments) rest)
    | .callLivePair destination name left right =>
      ([], match prepareLivePair session destination name left right with
        | .ok invocation => .calling invocation rest
        | .error failure => .finished session (operandFailure failure))
    | .callLiveFields destination name actuals =>
      ([], match prepareLiveCall session destination name actuals with
        | .ok invocation => .calling invocation rest
        | .error failure => .finished session (operandFailure failure))
    | .callTupleIdentity destination name test =>
      ([], match prepareTupleIdentityCall session destination name test with
        | .ok invocation => .calling invocation rest
        | .error error => .finished session error)
    | .callTupleFromListDisplay _ contents outer =>
      let (completion, lists) := tupleFromListDisplayCompletion session contents outer
      ([], .finished { session with lists } completion)
    | .callListDisplay destination name display =>
      ([], advanceListDisplayCall session destination name display rest)
    | .adjacentKeywordDiscard name value =>
      ([], .calling (session.prepareCall .discard (.readGlobal name) [.literal (.int value)]) rest)
    | .assertCall plan => ([], .calling (prepareCallAssertion session plan) rest)
    | .assertImmediateLambda fn arguments expected =>
      ([], .calling (prepareImmediateLambdaAssertion session fn arguments expected) rest)
    | .readInlineFunctionActual site fn =>
      ([], match prepareInlineFunctionActual session site fn with
        | .ok invocation => .calling invocation rest
        | .error error => .finished session (operandFailure error))
    | .assertChainedMessage test message =>
      ([], .callingAssertion (prepareChainedCondition session test) (.condition message) rest)
    | .assertStarredListNone callee spread =>
      ([], match prepareStarredListAssertion session callee spread with
        | .ok invocation => .callingAssertion invocation .returnedNone rest
        | .error error => .finished session error)
    | .assertPositionalNone callee actuals =>
      ([], .callingAssertion (preparePositionalNoneAssertion session callee actuals) .returnedNone rest)
    | .nestedCall destination name arguments =>
      ([], .calling (prepareNestedCall session destination name arguments) rest)
    | .chainedCall destination factory inputs arguments =>
      ([], .calling (prepareChainedCall session destination factory inputs arguments) rest)
    | .bindSetAlgebra name op left right =>
      ([], .calling (prepareSetBinding session name op left right) rest)
    | .bindAttribute name read =>
      ([], match read.prepareIn session.heap session.globals with
      | .ok value heap => .ready ({ session with heap }.bindGlobal name value) rest
      | .error failure heap => .finished { session with heap } (operandFailure failure))
    | .bindClosure destination receiver call projection =>
      ([], .calling (prepareClosureBinding session destination receiver call projection) rest)
    | .attributeCall destination read arguments =>
      let invocation := prepareNestedCallWith session destination arguments fun callee body =>
        .store callee read.lower body
      ([], .calling invocation rest)
    | .classMethodChain read arguments =>
      ([], .calling (prepareClassMethodChain session read arguments) rest)
  | .trying progress rest =>
    let (events, reached) := advanceTry table progress
    (events, resumeTry reached rest)
  | .calling invocation rest =>
    let (log, residual) := invocation.runPrefix table 1
    (log, settleModuleCall residual rest (.calling residual rest))
  | .callingFinite invocation active rest =>
    let (log, residual) := { invocation with state := active.project }.runPrefix table 1
    (log, settleModuleCall residual rest (.calling residual rest))
  | .callingAssertion invocation stage rest =>
    let (log, residual) := invocation.runPrefix table 1
    (log, match residual.finish? with
      | none => .callingAssertion residual stage rest
      | some observation => settleChainedAssertion stage rest observation)
  | .callingAssertionFinite invocation active stage rest =>
    let (log, residual) := { invocation with state := active.project }.runPrefix table 1
    (log, match residual.finish? with
      | none => .callingAssertion residual stage rest
      | some observation => settleChainedAssertion stage rest observation)

def startFiniteChain {scope : Scope} (invocation : Invocation) (rest : List (Instruction scope)) : State scope :=
  match invocation.state with
  | .running heap frame body [] =>
    .callingFinite invocation (.running ⟨SelectedTupleEquality.finiteHeap heap, frame⟩ body []) rest
  | _ => .calling invocation rest

def startFiniteAssertion {scope : Scope} (rest : List (Instruction scope))
    (invocation : Invocation) (stage : AssertionStage) : State scope :=
  match invocation.state with
  | .running heap frame body [] =>
    .callingAssertionFinite invocation (.running ⟨SelectedTupleEquality.finiteHeap heap, frame⟩ body []) stage rest
  | _ => .callingAssertion invocation stage rest

/-- The finite presentation uses the same module instructions, state and fuel,
with association-list executor steps for selected invocations and decorator phases. -/
def advanceFinite {scope : Scope} (rows : Core.Closure.Finite.Executor.CodeRows) :
    State scope → List Event × State scope
  | .ready session (.descriptorStore plan :: rest) => finishDescriptor session rest
    (LinkedDescriptor.runStore (finiteDecorationRunner rows) session 128 plan)
  | .ready session (.descriptorSet plan allowPlain :: rest) => finishDescriptor session rest
    (LinkedDescriptor.runSet (finiteDecorationRunner rows) session 128 plan allowPlain)
  | .ready session (.classFieldStore plan :: rest) => finishDescriptor session rest
    (LinkedDescriptor.runClassFieldStore (finiteDecorationRunner rows) session 128 plan)
  | .ready session (.descriptorFieldComparison plan :: rest) => finishDescriptor session rest
    (LinkedDescriptor.runFieldComparison (finiteDecorationRunner rows) session 128 plan)
  | .ready session (.descriptorAssertRead plan :: rest) => finishDescriptor session rest
    (LinkedDescriptor.runAssertRead (finiteDecorationRunner rows) session 128 plan)
  | .ready session (.classSuiteInstance plan :: rest) =>
    runClassSuiteInstance (finiteDecorationRunner rows) session plan rest
  | .ready session (.decorate name target decorators :: rest) =>
    runDecoration rows.project (finiteDecorationRunner rows) session name target decorators rest
  | .ready session (.decorateFunctionModule name target decorators :: rest) =>
    runDecoration rows.project (finiteDecorationRunner rows) session name target decorators rest true
  | .ready session (.readInlineFunctionActual site fn :: rest) =>
    ([], match prepareInlineFunctionActual session site fn with
      | .ok invocation => startFiniteChain invocation rest
      | .error error => .finished session (operandFailure error))
  | .ready session (.classMethodChain read arguments :: rest) =>
    ([], startFiniteChain (prepareClassMethodChain session read arguments) rest)
  | .ready session (.itemMutation (.storeAttribute source receiver field) :: rest) =>
    ([], startFiniteChain (prepareItemMutation session (.storeAttribute source receiver field)) rest)
  | .ready session (.callLivePair destination name left right :: rest) =>
    ([], match prepareLivePair session destination name left right with
      | .ok invocation => startFiniteChain invocation rest
      | .error failure => .finished session (operandFailure failure))
  | .ready session (.callLiveFields destination name actuals :: rest) =>
    ([], match prepareLiveCall session destination name actuals with
      | .ok invocation => startFiniteChain invocation rest
      | .error failure => .finished session (operandFailure failure))
  | .ready session (.callClassCell site :: rest) =>
    ([], beginClassCellCall session site fun invocation => startFiniteChain invocation rest)
  | .ready session (.linkedOrder plan :: rest) =>
    ([], beginLinkedOrder session plan (startFiniteAssertion rest))
  | .ready session (.linkedIndex plan :: rest) =>
    ([], beginLinkedIndex session plan (startFiniteAssertion rest))
  | .ready session (.constructMembership test :: rest) =>
    ([], beginConstructMembership session test rest (startFiniteAssertion rest))
  | .callingAssertionFinite invocation active stage rest =>
    let (log, reached) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals invocation.classBuilder 1 active
    let residual := { invocation with state := reached.project }
    (log, match residual.finish? with
      | none => .callingAssertionFinite residual reached stage rest
      | some observation => settleChainedAssertion stage rest observation)
  | .callingFinite invocation active rest =>
    let (log, reached) := Core.Closure.Finite.Executor.runPrefixWith rows invocation.globals
      invocation.classBuilder 1 active
    let residual := { invocation with state := reached.project }
    (log, settleModuleCall residual rest (.callingFinite invocation reached rest))
  | .afterPublication session closure candidate rest =>
    ([], activatePublication rows.project (some rows) session closure candidate rest)
  | .afterCallbackPublication session closure site rest =>
    ([], activateCallback rows.project (some rows) session closure site rest)
  | current => advance rows.project current

def runPrefix {scope : Scope} (table : CodeTable) : Nat → State scope → List Event × State scope
  | 0, state => ([], state)
  | _ + 1, .finished session completion => ([], .finished session completion)
  | fuel + 1, state =>
    let (log, next) := advance table state
    let (tail, residual) := runPrefix table fuel next
    (log ++ tail, residual)

def runPrefixFinite {scope : Scope} (rows : Core.Closure.Finite.Executor.CodeRows) : Nat → State scope → List Event × State scope
  | 0, state => ([], state)
  | _ + 1, .finished session completion => ([], .finished session completion)
  | fuel + 1, state =>
    let (log, next) := advanceFinite rows state
    let (tail, residual) := runPrefixFinite rows fuel next
    (log ++ tail, residual)

def Compiled.start {source : Source.Module} (compiled : Compiled source)
    (globals : Core.Module.Globals := .empty) : State compiled.checked.tree.scope :=
  .ready (seed globals) compiled.instructions

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run
