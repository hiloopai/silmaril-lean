module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Defs
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClosedGuard.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.NumericArgument.Thms
public import Silmaril.Languages.Python.Compile.ModuleEntry.Thms
import Silmaril.Languages.Python.Core.Binary64.Thms
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.TextSlice
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.ListIdentity
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralTupleExpansion
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.SavedDefinitionReturn

public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions

open Silmaril.Numeric.Ieee754 (F64)
open Silmaril.Numeric.Ieee754.AdjacentRounding (NearestEven)
open Silmaril.Numeric.Ieee754.RationalRounding (magnitude)
open Silmaril.Numeric.Ieee754.Binary64Signs (magnitudeBits)

theorem CallValueTranslation.float64_nearestEven {scope : Source.Scope}
    {source : Source.Expr} {value : F64.Finite}
    (checked : CallValueTranslation scope source (.float64 value)) :
    ∃ negative coefficient exponent, decimalCallLiteral? source = some (negative, coefficient, exponent) ∧
      value.val.signBit = negative ∧
      NearestEven magnitude (Core.Binary64.decimalMagnitude coefficient exponent) (magnitudeBits value.val.bits).toNat := by
  cases checked with
  | float64 literal =>
    cases literal with
    | @rounded negative coefficient exponent shape result =>
      exact ⟨negative, coefficient, exponent, shape, Core.Binary64.ofDecimal_nearestEven result⟩

theorem lowerArgumentOperand_numeric (scope : Source.Scope) {source : Source.Expr}
    {result : NumericArgument.Result} (checked : NumericArgument.check source = some result) :
    lowerArgumentOperand scope source = .ok ⟨result.operand scope, .numeric checked⟩ := by
  unfold lowerArgumentOperand
  split <;> rename_i found <;> simp [checked] at found
  cases found; rfl

/-- A successful expansion keeps all expressions in source order and
admits at most four exact-integer positional actuals. -/
theorem literalTupleExpansion_spec {arguments flattened : List (Source.ArgumentKind × Source.Expr)}
    (expanded : literalTupleExpansion? arguments = some flattened) :
    ∃ leading items, arguments = leading ++ [(.unpackIterable, .tuple items)] ∧
      flattened = leading ++ items.map (.positional, ·) ∧ flattened.length ≤ 4 ∧
      flattened.all (fun argument => (exactIntActual? argument).isSome) = true :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.literalTupleExpansion_spec expanded

/-- The lambda profile checks the return separately and stores exactly the
same ordered literal suffix as a checked definition. -/
theorem savedLambdaDefaults_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {body : Source.Expr} {parameters : Core.Closure.Parameters (Compile.Closure.frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedLambdaDefaults? scope declaration body = some ⟨parameters, saved⟩) :
    savedLambdaReturn scope declaration body = true ∧
    Compile.Closure.Body.savedIntDefaults? scope declaration = some ⟨parameters, saved⟩ ∧
    (declaration.dropWhile (·.defaultValue.isNone)).mapM (fun parameter => match parameter.defaultValue with
      | some (.integer value) => some (Core.Closure.Value.int value)
      | _ => none) = some saved.values :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda.savedLambdaDefaults_readback checked

/-- The named definition admits exactly a checked tuple return and uses
the existing ordered mixed signature checker. -/
theorem savedDefinitionCollector_readback {scope : Source.Scope} {declaration : List Source.Parameter}
    {source : List Source.Stmt} {parameters : Core.Closure.Parameters (Compile.Closure.frameLayout scope)}
    {saved : Core.Closure.Call.PositionalDefaults parameters}
    (checked : savedDefinitionCollector? scope declaration source = some ⟨parameters, saved⟩) :
    ∃ items, source = [.return_ (some (.tuple items))] ∧
      savedLambdaReturn scope declaration (.tuple items) = true ∧
      Compile.Closure.Body.savedIntCollector? scope declaration = some ⟨parameters, saved⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.savedDefinitionCollector_readback checked

/-- Each item is an own local formal; the existing tuple body translation
relates the source and operand lists without sorting or deduplication. -/
theorem savedLambdaTuple_items {scope : Source.Scope} {declaration : List Source.Parameter}
    {items : List Source.Expr} (checked : savedLambdaReturn scope declaration (.tuple items) = true) :
    items ≠ [] ∧ items.length ≤ 3 ∧
      ∀ item ∈ items, ∃ formal slot, item = .name formal ∧
        declaration.any (fun parameter => parameter.name == formal) = true ∧
        ∃ binding, Compile.Closure.Body.lowerSlot scope formal = .ok ⟨.local slot, binding⟩ :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.LiteralDefaultLambda.savedLambdaTuple_items checked

theorem Positional.length {scope : Source.Scope} {sources targets}
    (translated : Positional scope sources targets) : targets.length = sources.length :=
  match translated with
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (Positional.length tail)

theorem FlatTupleItems.length {scope : Source.Scope} {elements items}
    (checked : FlatTupleItems scope elements items) : items.length = elements.length :=
  match checked with
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (FlatTupleItems.length tail)

theorem CallArguments.length {scope : Source.Scope} {sources targets}
    (translated : CallArguments scope sources targets) : targets.length = sources.length :=
  match translated with
  | .nil => rfl
  | .cons _ tail => congrArg Nat.succ (CallArguments.length tail)

theorem global_read_resolved {scope : Source.Scope} {name : Source.Name}
    (global : Compile.Closure.Body.GlobalRead scope name) :
    scope.access name = some .implicitGlobal ∨ scope.access name = some .declaredGlobal :=
  match global with
  | .implicit access => Or.inl access
  | .declared access => Or.inr access

theorem sequenceLengthTest_tagged {scope : Source.Scope} {source right : Source.Expr}
    {operator : Source.Comparison} {sequence : ClosedSequence} {operand : Operand scope} {equal : Bool}
    (reference : GlobalReference scope "len") (argument : ClosedSequence.ValueOf source sequence)
    (comparison : lengthEquality? operator = some equal)
    (expected : OperandTranslation scope right operand) (scalar : operand.comparable = true) :
    (sequenceLengthTest? scope
      (.assert_ (.comparison (.callWith (.name "len") [(.positional, source)]) [(operator, right)]) none)).map
        Subtype.val = some ⟨reference, sequence.values.length, operand, equal⟩ := by
  simp only [sequenceLengthTest?, callExpression?, checkClosedSequence_complete argument,
    global_reference reference, operand_complete expected, Except.toOption, bind, Option.bind, scalar, dite_true]
  split <;> simp_all

theorem integerBuiltinTest_ordinal_tagged {scope : Source.Scope} {right : Source.Expr}
    {comparison : Source.Comparison} {point : UInt32} {operand : Operand scope} {equal : Bool}
    (reference : GlobalReference scope "ord") (valid : point.toNat < 0x110000)
    (identified : integerEquality? comparison = some equal)
    (checked : OperandTranslation scope right operand) (scalar : operand.comparable = true) :
    (integerBuiltinTest? scope
      (.assert_ (.comparison (.callWith (.name "ord") [(.positional, .text [point])]) [(comparison, right)]) none)).map
        Subtype.val = some ⟨.ordinal point valid, reference, operand, equal⟩ := by
  simp only [integerBuiltinTest?, sequenceLengthTest?, ordinalTest?, callExpression?, global_reference reference,
    operand_complete checked, Except.toOption, bind, Option.bind, valid, scalar, dite_true]
  split <;> simp_all
  split <;> simp_all

theorem listConstructorArguments_complete {arguments : List (Source.ArgumentKind × Source.Expr)}
    {argument : ListConstructorArgument} (checked : ListConstructorArguments arguments argument) :
    (listConstructorArguments? arguments).map Subtype.val = some argument := by
  cases checked <;> simp [listConstructorArguments?]
  all_goals split <;> simp_all

theorem boolCallArgument_positional {scope : Source.Scope} {source : Source.Expr} {operand : Operand scope}
    (checked : OperandTranslation scope source operand) (scalar : operand.comparable = true) :
    (boolCallArgument? scope [(.positional, source)]).map Subtype.val = some (some operand) := by
  simp [boolCallArgument?, operand_complete checked, Except.toOption, scalar]

/-- A checked literal branch contributes the selected actions in order at
the current lexical child index, ahead of the rest of the module. -/
theorem lowerPlan_literalIf {tree : Source.ScopeTree} {index : Nat}
    {guard : Source.Expr} {yes no rest : List Source.Stmt}
    {selected : List (ModuleEntry.Action tree.scope)} {tail : List (Action tree.scope)}
    {tailTranslation : Translation tree index rest tail}
    (checked : ModuleEntry.Translation tree.scope [.if_ guard yes no] selected)
    (remaining : lowerPlan tree index rest = .ok ⟨tail, tailTranslation⟩) :
    (lowerPlan tree index (.if_ guard yes no :: rest)).toOption.map Subtype.val =
      some (selected.map .scalar ++ tail) := by
  simp [lowerPlan, LinkedDescriptor.checkStore_if, LinkedDescriptor.checkSet_if,
    LinkedDescriptor.checkClassFieldStore_if, LinkedDescriptor.checkFieldComparison_if, LinkedDescriptor.checkAssertRead_if,
    ClosedGuard.ordinaryIf_omitted_none checked, callSite?, binding?,
    FixedKeywordCollector.call?, FixedKeywordCollector.indexed?, Compile.Closure.Body.assignment?,
    Proofs.Languages.Python.Compile.ModuleEntry.Functions.ordinaryIf_textSliceGuard_none checked,
    Proofs.Languages.Python.Compile.ModuleEntry.Functions.ordinaryIf_listIdentity_none checked,
    ModuleClass.use_if, ModuleEntry.statements_complete checked, remaining, Except.toOption]; rfl

theorem ItemMutation.mapM_storeAttribute_sourceError {α β ε : Type} (prepare : α → Except ε β)
    (source receiver : α) (field : String) (failure : ε) (failed : prepare source = .error failure) :
    ItemMutation.mapM prepare (.storeAttribute source receiver field) = .error failure := by
  rw [ItemMutation.mapM, failed]
  rfl

/-- The adjacent keyword proof supplies exactly the one slot of the checked definition. -/
theorem AdjacentKeywordDiscard.parameterCount {tree : Source.ScopeTree} {index name declaration body child
    parameters code statement value}
    (shape : AdjacentKeywordDiscard name declaration statement value)
    (definition : DefinitionTranslation tree index declaration body child parameters code) :
    parameters.slots.length = 1 := by
  cases shape
  simpa using congrArg List.length definition.parameterOrder

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions
