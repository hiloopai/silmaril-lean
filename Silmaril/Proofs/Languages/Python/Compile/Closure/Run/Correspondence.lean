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
  | readStockClass read | isNone read | instanceDictionary read | readAttribute read
  | eqTuple read | eqDictionary read | eqItemInt read | dictLacks read => simp [operand?, name_read_complete read]
  | stockObjectNe first second | eqNames first second | classIs first second | classValueIs first second
  | eqTupleLen first second =>
    simp [operand?, name_read_complete first, name_read_complete second]
  | explicitTypeNew r m n b s =>
    simp [operand?, name_read_complete r, name_read_complete m, name_read_complete n,
      name_read_complete b, name_read_complete s]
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
  | store value | discard value => simp [tryAction?, operand_complete value]
  | storeAttribute value receiver => simp [tryAction?, argument_complete value, operand_complete receiver]
  | assert test => simp [tryAction?, operand_complete test]
  | assertMessage test payload => simp [tryAction?, operand_complete test, argument_complete payload]
  | assertIntegerMessage tests payload | assertConjunction tests payload =>
    simp [tryAction?, translate_list_complete (translate := operand?) (fun h => operand_complete h) tests,
      operand_complete payload]
  | reraise => rfl

mutual
  private theorem finally_step_complete {layout : Layout} {source : Body.FinallyStep layout}
      {target : Core.Closure.Try.Finally.Step layout (Operand layout)} (checked : FinallyStepTranslation source target) :
      finallyStep? source = some ⟨target, checked⟩ := by
    cases checked with
    | action action => simp [finallyStep?, try_action_complete action]
    | storeGlobal read | ret read => simp [finallyStep?, operand_complete read]
    | parallel inputs =>
      simp [finallyStep?, translate_list_complete (translate := operand?) (fun h => operand_complete h) inputs]
    | branch read first second | each read first second | while_ read first second =>
      simp [finallyStep?, operand_complete read, finally_steps_complete first, finally_steps_complete second]
    | breakOn input filter => simp [finallyStep?, operand_complete input, operand_complete filter]
    | protect first second => simp [finallyStep?, finally_steps_complete first, finally_steps_complete second]
    | break_ | continue_ => simp [finallyStep?]
  termination_by sizeOf source

  private theorem finally_steps_complete {layout : Layout} {source : List (Body.FinallyStep layout)}
      {target : List (Core.Closure.Try.Finally.Step layout (Operand layout))}
      (checked : ListTranslation FinallyStepTranslation source target) :
      finallySteps? source = some ⟨target, checked⟩ := by
    cases checked with
    | nil => simp [finallySteps?]
    | cons first tail => simp [finallySteps?, finally_step_complete first, finally_steps_complete tail]
  termination_by sizeOf source
end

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
  | retCapturedInt | returnClosure => rfl
  | returnClosureCall arguments => simp [lowerCode, arguments_complete arguments]
  | retLocalCall arguments => simp [lowerCode, arguments_complete arguments]
  | retGlobalCall arguments => simp [lowerCode, arguments_complete arguments]


  | assert test _ remaining | assertCallEqual test _ remaining => simp [lowerCode, operand_complete test, remaining]
  | assertFreeVars read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | assertCellVars read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | assertCodeNames read _ remaining => simp [lowerCode, name_read_complete read, remaining]
  | discardCall callee arguments _ remaining =>
    simp [lowerCode, operand_complete callee, arguments_complete arguments, remaining]
  | defineClass checked _ tail | mutate checked _ tail =>
    simp only [lowerCode]
    split <;> simp_all
    rename_i plan selected
    exact Option.some.inj (selected.symm.trans checked)
  | tryExcept plan _ remaining => simp [lowerCode, try_plan_complete plan, remaining]
  | tryFinally first final _ remaining =>
    simp [lowerCode, translate_list_complete (translate := finallyStep?) (fun h => finally_step_complete h) first,
      translate_list_complete (translate := finallyStep?) (fun h => finally_step_complete h) final, remaining]
  | tryBareElse first arm normal _ remaining =>
    simp [lowerCode, translate_list_complete (translate := finallyStep?) (fun h => finally_step_complete h) first,
      translate_list_complete (translate := finallyStep?) (fun h => finally_step_complete h) arm,
      translate_list_complete (translate := finallyStep?) (fun h => finally_step_complete h) normal, remaining]
  | tryClass checked plan _ remaining =>
    simp only [lowerCode, try_plan_complete plan, remaining]
    split <;> simp_all
    rename_i classPlan selected
    exact Option.some.inj (selected.symm.trans checked)
  | tryCall operand plan _ remaining =>
    simp [lowerCode, operand_complete operand, try_plan_complete plan, remaining]
  | assignGlobal value _ remaining => simp [lowerCode, operand_complete value, remaining]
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
          varnames := definition.varnames
          fixedNames := definition.fixedNames
          collectPositionals := definition.collectPositionals
          savedPositionals := definition.savedPositionals,
          exactNullary := definition.exactNullary
          keywordCollector := definition.keywordCollector } := by
  obtain ⟨definition, original, resolved⟩ := Link.resolve_reference compiled.sourceBody emitted
  obtain ⟨target, translated, lookup⟩ := table_entry compiled.lowered original
  exact ⟨definition, target, resolved, translated, resolve_iff.mpr lookup⟩

end Silmaril.Proofs.Languages.Python.Compile.Closure.Run
