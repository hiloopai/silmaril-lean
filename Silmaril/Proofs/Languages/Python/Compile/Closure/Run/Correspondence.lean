module

public import Silmaril.Languages.Python.Compile.Closure.Run.Defs
public import Silmaril.Languages.Python.Compile.Closure.Link.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Compile.Closure.Run

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.Closure
open Compile.Closure.Run (ArgumentTranslation ArgumentsTranslation Compiled ExecutorEntry
  NameReadTranslation PreparedArgumentTranslation PreparedArgumentsTranslation OperandTranslation
  TableTranslation Translation argument? arguments? executorEntry lowerCode nameRead? preparedArgument? preparedArguments? operand?)
open Compile.Closure.Run
open Core.Closure (Layout)
open Core.Closure.Executor (NameRead Operand PreparedArgument)
open Core.Closure.Dispatch (Definition resolve resolve_iff)

private theorem name_read_complete {layout : Layout} {source : Body.Expr layout} {target : NameRead layout}
    (translated : NameReadTranslation source target) : nameRead? source = some ⟨target, translated⟩ := by
  cases translated <;> rfl

private theorem operand_complete {layout : Layout} {source : Body.Expr layout} {target : Operand layout}
    (translated : OperandTranslation source target) : operand? source = some ⟨target, translated⟩ := by
  induction translated with
  | addInt _ _ first second => simp [operand?, first, second]
  | mulInt _ _ first second => simp [operand?, first, second]
  | readStockClass read | instanceDictionary read => simp [operand?, name_read_complete read]
  | stockObjectNe first second => simp [operand?, name_read_complete first, name_read_complete second]
  | _ => rfl

private theorem prepared_argument_complete {layout : Layout} {source : Body.Expr layout}
    {target : PreparedArgument layout} (translated : PreparedArgumentTranslation source target) :
    preparedArgument? source = some ⟨target, translated⟩ := by
  cases translated with
  | name read => cases read <;> rfl
  | text _ => rfl
  | nullaryCall callee => simp [preparedArgument?, name_read_complete callee]

private theorem prepared_arguments_complete {layout : Layout} {sources : List (Body.Expr layout)}
    {targets : List (PreparedArgument layout)} (translated : PreparedArgumentsTranslation sources targets) :
    preparedArguments? sources = some ⟨targets, translated⟩ := by
  induction translated with
  | nil => rfl
  | cons first _ ih => simp [preparedArguments?, prepared_argument_complete first, ih]

private theorem argument_complete {layout : Layout} {source : Body.Expr layout} {target : Operand layout}
    (translated : ArgumentTranslation source target) : argument? source = some ⟨target, translated⟩ := by
  cases translated with
  | text _ => rfl
  | preparedCall callee inputs => simp [argument?, name_read_complete callee, prepared_arguments_complete inputs]
  | operand checked =>
    have complete := operand_complete checked
    cases checked <;> simp [argument?, complete]

private theorem arguments_complete {layout : Layout} {sources : List (Body.Expr layout)}
    {targets : List (Operand layout)} (translated : ArgumentsTranslation sources targets) :
    arguments? sources = some ⟨targets, translated⟩ := by
  induction translated with
  | nil => rfl
  | cons first _ ih => simp [arguments?, argument_complete first, ih]

private theorem translate_list_complete {Input Output : Type} {relation : Input → Output → Prop}
    {translate : (source : Input) → Option {target // relation source target}}
    (complete : ∀ {source target} (checked : relation source target), translate source = some ⟨target, checked⟩)
    {source target} (checked : ListTranslation relation source target) :
    translateList? translate source = some ⟨target, checked⟩ := by
  induction checked with
  | nil => rfl
  | cons first _ ih => simp [translateList?, complete first, ih]

private theorem try_action_complete {layout : Layout} {source : Body.TryAction layout}
    {target : Core.Closure.Try.Action layout (Operand layout)} (checked : TryActionTranslation source target) :
    tryAction? source = some ⟨target, checked⟩ := by
  cases checked with
  | store value => simp [tryAction?, operand_complete value]
  | storeAttribute value receiver => simp [tryAction?, argument_complete value, operand_complete receiver]
  | assert test => simp [tryAction?, operand_complete test]
  | assertMessage test payload => simp [tryAction?, operand_complete test, argument_complete payload]
  | reraise => rfl

private theorem try_filter_complete {layout : Layout} {source : Core.Closure.Try.Filter (Body.Expr layout)}
    {target : Core.Closure.Try.Filter (NameRead layout)} (checked : TryFilterTranslation source target) :
    tryFilter? source = some ⟨target, checked⟩ := by
  cases checked with
  | named read => simp [tryFilter?, name_read_complete read]
  | tuple reads => simp [tryFilter?, translate_list_complete (translate := nameRead?) (fun h => name_read_complete h) reads]

private theorem try_handler_complete {layout : Layout} {source : Body.TryHandler layout}
    {target : TryHandler layout} (checked : TryHandlerTranslation source target) :
    tryHandler? source = some ⟨target, checked⟩ := by
  cases checked with
  | bare suite => simp [tryHandler?, translate_list_complete (translate := tryAction?) (fun h => try_action_complete h) suite]
  | filtered test suite => simp [tryHandler?, try_filter_complete test, translate_list_complete (translate := tryAction?) (fun h => try_action_complete h) suite]

private theorem try_plan_complete {layout : Layout} {source : Body.TryPlan layout}
    {target : TryPlan layout} (checked : TryPlanTranslation source target) :
    tryPlan? source = some ⟨target, checked⟩ := by
  cases target
  simp [tryPlan?, translate_list_complete (translate := tryAction?) (fun h => try_action_complete h) checked.body,
    translate_list_complete (translate := tryHandler?) (fun h => try_handler_complete h) checked.handlers,
    translate_list_complete (translate := tryAction?) (fun h => try_action_complete h) checked.otherwise]

theorem lower_complete {layout : Layout} {source : Link.Code layout}
    {target : Core.Closure.Executor.Body layout} (translated : Translation source target) :
    lowerCode source = some ⟨target, translated⟩ := by
  induction translated with
  | ret value =>
    have complete := operand_complete value
    cases value <;> simp [lowerCode, complete]
  | returnClosure => rfl
  | returnClosureCall arguments => simp [lowerCode, arguments_complete arguments]
  | retLocalCall arguments => simp [lowerCode, arguments_complete arguments]
  | retGlobalCall arguments => simp [lowerCode, arguments_complete arguments]


  | assert test _ remaining => simp [lowerCode, operand_complete test, remaining]
  | assertFreeVars read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | assertCellVars read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | assertCodeNames read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | discardCall callee arguments _ remaining =>
    simp [lowerCode, operand_complete callee, arguments_complete arguments, remaining]
  | defineClass checked _ tail =>
    simp only [lowerCode]
    split <;> simp_all
    rename_i plan selected
    exact Option.some.inj (selected.symm.trans checked)
  | tryExcept plan _ remaining => simp [lowerCode, try_plan_complete plan, remaining]
  | assign value _ remaining =>
    have complete := operand_complete value
    cases value <;> simp [lowerCode, complete, remaining]
  | call callee arguments _ remaining =>
    simp [lowerCode, operand_complete callee, arguments_complete arguments, remaining]
  | closure _ remaining => simp [lowerCode, remaining]

theorem lower_rejected_iff {layout : Layout} (source : Link.Code layout) :
    lowerCode source = none ↔ ¬∃ target, Translation source target := by
  constructor
  · rintro absent ⟨_, translated⟩
    rw [lower_complete translated] at absent
    contradiction
  · intro noTranslation
    cases lowered : lowerCode source with
    | none => rfl
    | some target => exact False.elim (noTranslation ⟨target.val, target.property⟩)

theorem table_entry {blocks : List Link.Block} {entries : List ExecutorEntry}
    (translation : TableTranslation blocks entries) {key : Nat} {block : Link.Block}
    (found : blocks[key]? = some block) :
    ∃ body, Translation block.entry.definition.body body ∧
      entries[key]? = some (executorEntry block body) := by
  induction translation generalizing key with
  | nil => simp at found
  | @cons first body rest targets head tail ih =>
    cases key with
    | zero =>
      have same : first = block := Option.some.inj found
      subst block
      exact ⟨body, head, rfl⟩
    | succ n => exact ih found

theorem resolve_entry {source : Source.Module} (compiled : Compiled source) :
    ∃ target : Core.Closure.Executor.Body compiled.entry.layout,
      Translation (Link.linkBody 1 compiled.sourceBody.moduleTree compiled.sourceBody.code).code target ∧
      resolve compiled.table compiled.entry = .ok
        { parameters := compiled.sourceBody.parameters
          body := target
          freevars := (Link.link compiled.sourceBody).entryFreeVars
          cellvars := (Link.link compiled.sourceBody).entryCellVars
          codeNames := (Link.link compiled.sourceBody).entryCodeNames } := by
  obtain ⟨target, translated, lookup⟩ := table_entry compiled.lowered (key := 0) rfl
  exact ⟨target, translated, resolve_iff.mpr lookup⟩

theorem resolve_reference {source : Source.Module} (compiled : Compiled source)
    {path : Source.BlockPath} {ref : Core.Closure.CodeRef}
    (emitted : (path, ref) ∈ (Link.link compiled.sourceBody).references) :
    ∃ (definition : Definition Link.Code ref.layout) (target : Core.Closure.Executor.Body ref.layout),
      resolve (Link.link compiled.sourceBody).table ref = .ok definition ∧
      Translation definition.body target ∧
      resolve compiled.table ref = .ok
        { parameters := definition.parameters
          body := target
          freevars := definition.freevars
          cellvars := definition.cellvars
          codeNames := definition.codeNames
          varnames := definition.varnames } := by
  obtain ⟨definition, original, resolved⟩ := Link.resolve_reference compiled.sourceBody emitted
  obtain ⟨target, translated, lookup⟩ := table_entry compiled.lowered original
  exact ⟨definition, target, resolved, translated, resolve_iff.mpr lookup⟩

end Silmaril.Proofs.Languages.Python.Compile.Closure.Run
