module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run

open Silmaril.Languages.Python
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run

open Core.Closure.Executor in
theorem augAssign_missing_target (session : Core.Module.Functions.Session)
    (table : CodeTable) (name : String) (op : Core.Closure.IntegerAugment) (right : Argument)
    (trackTuple : Bool) (missing : session.heap.lookupGlobal session.globals name = none) :
    ((prepareAugmentedAssignment session name op right trackTuple).runPrefix table 1).2.state =
      .delivering session.heap [] (.error (.nameError name)) := by
  simp [prepareAugmentedAssignment, Core.Module.Functions.Session.invocation,
    Core.Module.Functions.Invocation.runPrefix, runPrefixWith, advanceWith,
    Operand.prepareIn, Operand.evalWith, readHeap, Preparation.ordinary, NameRead.evalIn, withHeap, fail, missing]

theorem prepareStarredCall_live (session : Core.Module.Functions.Session)
    (nonList : Core.Closure.Value → Core.Closure.Value → Completion)
    {callee spread : String} {selected : Core.Closure.Value} {object : Core.Closure.FlatList}
    {contents : List Core.Module.TupleDispatch.Element}
    (target : session.heap.lookupGlobal session.globals callee = some selected)
    (argument : session.heap.lookupGlobal session.globals spread = some (.flatList object))
    (live : session.heap.flatListContents? object = some contents) (bounded : contents.length ≤ 8) :
    prepareStarredCall session callee (.inl spread) nonList =
      .ok (session.prepareCall .discard (.literal selected)
        (contents.map fun item => .literal (Core.Closure.Value.ofTupleElement item))) := by
  simp [prepareStarredCall, expandStarredList, prepareExpandedStarredCall, target, argument, live, bounded]

theorem prepareProtectedStarredDiscard_scalar (session : Core.Module.Functions.Session)
    (table : Core.Closure.Executor.CodeTable) {name : String} {closure : Core.Closure.Function}
    {definition : Core.Closure.Dispatch.Definition Core.Closure.Executor.Body closure.code.layout}
    (target : session.heap.lookupGlobal session.globals name = some (.function closure))
    (resolved : Core.Closure.Dispatch.resolve table closure.code = .ok definition)
    (value : Core.Module.Value) :
    prepareProtectedStarredDiscard session table name (.inr value) =
      .error (.raised (.starredArgumentNotIterable closure value)) := by
  cases value <;> simp [prepareProtectedStarredDiscard, prepareStarredCall, protectedStarredNonList,
    protectedStarredNonListWith,
    target, embed, Core.Closure.Value.scalar?, resolved]

open Core.Closure.Executor in
private theorem prepareIntActuals {layout : Core.Closure.Layout} (session : Core.Module.Functions.Session)
    (frame : Core.Closure.Frame layout) (actuals : List Int) :
    evalArgumentsIn session.globals session.heap frame
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
        .ok (actuals.map Core.Closure.Value.int) session.heap := by
  induction actuals with
  | nil => rfl
  | cons value rest ih =>
    simp only [evalArgumentsIn] at ih ⊢
    simp [positionalIntOperands] at ih
    simp [positionalIntOperands, Core.Module.Functions.Operand.lower, prepareArguments,
      Operand.evalWith, pure, EStateM.pure, ih]

open Core.Closure.Executor in
theorem preparePositionalNoneInputs {layout : Core.Closure.Layout} (session : Core.Module.Functions.Session)
    (frame : Core.Closure.Frame layout) (callee : String) (actuals : List Int) :
    evalCallIn session.globals session.heap frame (.readGlobal callee)
      ((positionalIntOperands actuals).map Core.Module.Functions.Operand.lower) =
      match session.heap.lookupGlobal session.globals callee with
      | none => .error (.defined (.nameError callee)) session.heap
      | some saved => .ok (saved, actuals.map Core.Closure.Value.int) session.heap := by
  change prepareCall _ (fun heap => evalArgumentsIn session.globals heap frame _) session.heap = _
  cases h : session.heap.lookupGlobal session.globals callee <;>
    simp [prepareCall, Operand.evalWith, readHeap, withHeap, NameRead.evalIn, Preparation.ordinary, h, prepareIntActuals]

theorem lowerInstructions_scalarPrefix {scope : Source.Scope} (tree : Source.ScopeTree) (key : Nat)
    (actions : List (Compile.ModuleEntry.Action scope))
    (rest : List (Compile.ModuleEntry.Functions.Action scope)) :
    lowerInstructions tree key (actions.map .scalar ++ rest) =
      (lowerInstructions tree key rest).map fun (instructions, rows) =>
        (actions.map .scalar ++ instructions, rows) := by
  induction actions with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases lowerInstructions tree key rest with
    | error _ => rfl
    | ok result => cases result; rfl
  | cons action actions ih =>
    simp only [List.map_cons, List.cons_append, lowerInstructions, ih]
    cases lowerInstructions tree key rest <;> rfl

theorem runPrefix_append {scope : Source.Scope} (table : Core.Closure.Executor.CodeTable)
    (first second : Nat) (initial : State scope) :
    let (log, paused) := runPrefix table first initial
    let (tail, residual) := runPrefix table second paused
    runPrefix table (first + second) initial = (log ++ tail, residual) := by
  induction first generalizing initial with
  | zero => simp [runPrefix]
  | succ first advanceIH =>
    cases initial with
    | finished => cases second <;> simp [runPrefix]
    | ready => simp [runPrefix, Nat.succ_add, advanceIH, List.append_assoc]
    | calling | callingFinite | callingAssertion | callingAssertionFinite | trying | afterPublication | selectedTupleCall
    | afterCallbackPublication | selectedCallback =>
      simp [runPrefix, Nat.succ_add, advanceIH, List.append_assoc]

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.Run
