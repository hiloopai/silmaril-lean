module

public import Silmaril.Languages.Python.Core.Closure.Try.Finally.Defs
public import Silmaril.Languages.Python.Core.Closure.Try.Thms

public section
namespace Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Core.Closure.Try
open Silmaril.Languages.Python.Core.Closure.Try.Finally

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second} {leftGlobal : first → String → Value → first}
  {rightGlobal : second → String → Value → second}

private theorem root_project (cursor : Cursor layout operand) (env : first) (current : Completion) :
    mapReached project (routeExit.routeRoot cursor env current) = routeExit.routeRoot cursor (project env) current := by
  cases cursor <;> simp only [routeExit.routeRoot] <;> (try rfl)
  all_goals split <;> rfl

private theorem exit_project (cursor : Cursor layout operand) (env : first) (exit : Exit) :
    mapReached project (routeExit cursor env exit) = routeExit cursor (project env) exit := by
  cases cursor <;> simp only [routeExit] <;> (try rfl)
  all_goals split <;> first | rfl | exact root_project _ _ _

private theorem route_project (cursor : Cursor layout operand) (env : first) (current : Completion) :
    mapReached project (route cursor env current) = route cursor (project env) current :=
  exit_project cursor env (.complete current)

private theorem failure_project (cursor : Cursor layout operand) (env : first) (failure : Failure) :
    mapReached project (onFailure cursor env failure) = onFailure cursor (project env) failure := by
  cases failure <;> first | rfl | exact route_project cursor env (.error _)

private theorem evalParallel_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (inputs : List operand) (env : first) :
    mapReached project (evalParallel left inputs env) = evalParallel right inputs (project env) := by
  induction inputs generalizing env with
  | nil => rfl
  | cons head tail ih =>
    simp only [evalParallel, ← eval]
    cases left.eval env head with
    | error => rfl
    | ok value reached =>
      simp only [mapReached]
      rw [← ih]
      cases evalParallel left tail reached <;> rfl

private theorem writeParallel_project
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (writes : List (Destination layout × Value)) (env : first) :
    mapReached project (writeParallel left leftGlobal writes env) =
      writeParallel right rightGlobal writes (project env) := by
  induction writes generalizing env with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨destination, value⟩ := entry
    cases destination with
    | slot slot =>
      simp only [writeParallel, ← write]
      cases left.write env slot value with
      | ok reached => exact ih reached
      | error => rfl
    | global name => simpa only [writeParallel, ← globals] using ih (leftGlobal env name value)

private theorem breakOnFailure_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (cursor : Cursor layout operand) (filter : operand) (env : first) (failure : Failure) :
    mapReached project (breakOnFailure left cursor filter env failure) =
      breakOnFailure right cursor filter (project env) failure := by
  cases failure <;> try rfl
  case defined pending =>
    simp only [breakOnFailure, ← eval]
    cases left.eval env filter with
    | error failure after => exact failure_project cursor after failure
    | ok value after =>
      simp only [mapReached]
      cases checkedClass value with
      | error failure => exact failure_project cursor after failure
      | ok expected =>
        by_cases matched : expected.catches pending.classify
        · simpa only [matched, ↓reduceIte, mapReached] using exit_project (project := project) cursor after .break_
        · simpa only [matched, ↓reduceIte, mapReached] using failure_project (project := project) cursor after (.defined pending)

private theorem advanceSuite_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (acquire : ∀ env value, mapReached project (left.acquireIteration env value) = right.acquireIteration (project env) value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advanceSuite left leftGlobal env cursor) =
      advanceSuite right rightGlobal (project env) cursor := by
  cases actions : cursor.actions with
  | nil => simpa only [advanceSuite, actions] using route_project (project := project) cursor env (.ok none)
  | cons head rest =>
    cases head with
    | action action =>
      simp only [advanceSuite, actions, ← step_project eval heaps write]
      cases step left cursor.active? env action with
      | ok => rfl
      | error failure reached => exact failure_project cursor reached failure
    | storeGlobal name source =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached => simp [mapReached, globals]
      | error failure reached => exact failure_project cursor reached failure
    | ret source =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached => exact route_project cursor reached (.ok (some value))
      | error failure reached => exact failure_project cursor reached failure
    | parallel destinations inputs =>
      simp only [advanceSuite, actions, ← evalParallel_project eval]
      cases evalParallel left inputs env with
      | error failure reached => exact failure_project cursor reached failure
      | ok values reached =>
        simp only [mapReached]
        cases checkUnpackArity destinations.length values.length with
        | error failure => exact failure_project cursor reached failure
        | ok result =>
          cases result
          simp only [← writeParallel_project write globals]
          cases writeParallel left leftGlobal (destinations.zip values) reached with
          | ok value => cases value; rfl
          | error failure whereReached => exact failure_project cursor whereReached failure
    | branch test yes no =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env test with
      | ok value reached => cases value <;> rfl
      | error failure reached => exact failure_project cursor reached failure
    | each destination source freshList body otherwise =>
      simp only [advanceSuite, actions, ← eval]
      cases left.eval env source with
      | ok value reached =>
        simp only [mapReached, ← heaps]
        cases iterationItems? (left.heap reached) freshList value with
        | some items => rfl
        | none =>
          cases freshList with
          | true => rfl
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ← acquire]
            cases left.acquireIteration reached value with
            | ok => rfl
            | error failure after => exact failure_project cursor after failure
      | error failure reached => exact failure_project cursor reached failure
    | while_ => simp [advanceSuite, actions, mapReached]
    | breakOn destination input filter =>
      simp only [advanceSuite, actions, ← step_project eval heaps write]
      cases step left cursor.active? env (.store destination input) with
      | ok value => cases value; rfl
      | error failure reached => exact breakOnFailure_project eval cursor filter reached failure
    | protect => simp [advanceSuite, actions, mapReached]
    | break_ => simpa only [advanceSuite, actions] using exit_project cursor env .break_
    | continue_ => simpa only [advanceSuite, actions] using exit_project cursor env .continue_

theorem advance_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (acquire : ∀ env value, mapReached project (left.acquireIteration env value) = right.acquireIteration (project env) value)
    (next : ∀ env value, mapReached project (left.nextIteration env value) = right.nextIteration (project env) value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advance left leftGlobal env cursor) = advance right rightGlobal (project env) cursor := by
  cases cursor <;> try exact advanceSuite_project eval heaps write globals acquire _ _
  case forNext destination remaining body otherwise outer =>
    cases remaining with
    | snapshot remaining =>
      cases remaining with
      | nil => rfl
      | cons item remaining =>
        simp only [advance, ← write]
        cases left.write env destination item with
        | ok => rfl
        | error failure => exact failure_project outer env failure
    | live iterator =>
      simp only [advance, ← next]
      cases left.nextIteration env iterator with
      | error failure reached => exact failure_project outer reached failure
      | ok item reached =>
        cases item with
        | none => rfl
        | some value =>
          simp only [mapReached, ← write]
          cases left.write reached destination value with
          | ok => rfl
          | error failure => exact failure_project outer reached failure
  case whileTest test body otherwise outer =>
    simp only [advance, ← eval]
    cases left.eval env test with
    | error failure reached => exact failure_project outer reached failure
    | ok value reached =>
      by_cases taken : value.truth (left.heap reached) = true <;>
        simp [mapReached, ← heaps, taken]
  case unwind pending outer => exact exit_project outer env pending

end Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally
