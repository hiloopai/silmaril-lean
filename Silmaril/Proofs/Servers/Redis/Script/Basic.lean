module

public import Silmaril.Servers.Redis.Script.Defs
import Silmaril.Servers.Redis.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Script

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Script

private theorem invoke_agrees (store : Store) (id : Nat) (mode : Mode) (command : Command)
    (next : LuaValue → Store → Result)
    (agrees : ∀ value after, Redis.run after (next value after).schedule =
      ((next value after).calls, (next value after).store)) :
    let result := invoke store id mode command next
    Redis.run store result.schedule = (result.calls, result.store) := by
  -- Split the actual core reply to distinguish a raised error from a returned value.
  simp only [Result.schedule] at agrees
  cases h : step store command with
  | mk reply after =>
    cases mode <;> cases reply <;>
      simp [invoke, h, Result.schedule, runSchedule, agrees]

theorem eval_agrees (scope : Scope) (program : Program scope.keys.length scope.args.length)
    (store : Store) (id : Nat) :
    let result := program.eval scope store id
    Redis.run store result.schedule = (result.calls, result.store) := by
  induction program generalizing store id with
  | returnValue => rfl
  | returnCall mode command =>
    exact invoke_agrees store id mode (command.resolve scope) _ (by intros; rfl)
  | «continue» mode command next ih =>
    exact invoke_agrees store id mode (command.resolve scope) _ (fun _ after => ih after (id + 1))
  | ifError command onError onSuccess ihError ihSuccess =>
    apply invoke_agrees
    intro value after
    cases value <;> first | exact ihError after (id + 1) | exact ihSuccess after (id + 1)

private def RetainsPrefix (store : Store) (result : Result) (reason : ExecutionError) : Prop :=
  result.exit = .raised reason → ∃ front lastId command,
    result.schedule = front ++ [(lastId, command)] ∧
    (Redis.run store front).2 = result.store ∧
    step result.store command = (.error reason, result.store)

private theorem invoke_retains_prefix (store : Store) (id : Nat) (mode : Mode) (command : Command)
    (next : LuaValue → Store → Result) (reason : ExecutionError)
    (retains : ∀ value after, RetainsPrefix after (next value after) reason) :
    RetainsPrefix store (invoke store id mode command next) reason := by
  cases h : step store command with
  | mk reply after =>
    have continued (value : LuaValue) (raised : (next value after).exit = .raised reason) :
        ∃ front lastId lastCommand,
          (id, command) :: (next value after).schedule = front ++ [(lastId, lastCommand)] ∧
          (Redis.run store front).2 = (next value after).store ∧
          step (next value after).store lastCommand = (.error reason, (next value after).store) := by
      obtain ⟨front, lastId, lastCommand, schedule, ending, failed⟩ := retains value after raised
      exact ⟨(id, command) :: front, lastId, lastCommand, congrArg ((id, command) :: ·) schedule,
        by simpa only [runSchedule, h] using ending, failed⟩
    cases mode <;> cases reply <;>
      simp only [RetainsPrefix, invoke, h, Result.schedule, List.map_cons] <;>
      intro raised <;> try exact continued _ raised
    cases raised
    have same := error_preserves_store h
    subst after
    exact ⟨[], id, command, rfl, rfl, h⟩

theorem eval_raised_prefix (scope : Scope) (program : Program scope.keys.length scope.args.length)
    (store : Store) (id : Nat) (reason : ExecutionError) :
    let result := program.eval scope store id
    result.exit = .raised reason → ∃ front lastId command,
      result.schedule = front ++ [(lastId, command)] ∧
      (Redis.run store front).2 = result.store ∧
      step result.store command = (.error reason, result.store) := by
  change RetainsPrefix store (program.eval scope store id) reason
  induction program generalizing store id with
  | returnValue => intro impossible; cases impossible
  | returnCall mode command =>
    apply invoke_retains_prefix
    intro _ _ impossible
    cases impossible
  | «continue» mode command next ih =>
    exact invoke_retains_prefix store id mode (command.resolve scope) _ reason
      (fun _ after => ih after (id + 1))
  | ifError command onError onSuccess ihError ihSuccess =>
    apply invoke_retains_prefix
    intro value after
    cases value <;> first | exact ihError after (id + 1) | exact ihSuccess after (id + 1)

theorem call_error_stops (scope : Scope) (command : CommandExpr scope.keys.length scope.args.length)
    (next : Program scope.keys.length scope.args.length) (store after : Store) (id : Nat)
    (reason : ExecutionError) (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.continue .call command next).eval scope store id =
      ⟨.raised reason, [⟨id, command.resolve scope, .error reason⟩], store⟩ := by
  have same := error_preserves_store failed
  simp [Program.eval, invoke, failed, same]

theorem pcall_error_continues (scope : Scope)
    (command : CommandExpr scope.keys.length scope.args.length)
    (next : Program scope.keys.length scope.args.length) (store after : Store) (id : Nat)
    (reason : ExecutionError) (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.continue .pcall command next).eval scope store id =
      { next.eval scope store (id + 1) with
        calls := ⟨id, command.resolve scope, .error reason⟩ :: (next.eval scope store (id + 1)).calls } := by
  have same := error_preserves_store failed
  simp [Program.eval, invoke, failed, same]

theorem pcall_error_branch (scope : Scope)
    (command : CommandExpr scope.keys.length scope.args.length)
    (onError onSuccess : Program scope.keys.length scope.args.length)
    (store after : Store) (id : Nat) (reason : ExecutionError)
    (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.ifError command onError onSuccess).eval scope store id =
      { onError.eval scope store (id + 1) with
        calls := ⟨id, command.resolve scope, .error reason⟩ ::
          (onError.eval scope store (id + 1)).calls } := by
  have same := error_preserves_store failed
  simp [Program.eval, invoke, failed, same, LuaValue.ofReply]

theorem legal_eval_iff (initial final : Store) (front back : List (State.Op Action Reply))
    (id : Nat) (request : Eval) (reply : Reply) :
    State.Legal Script.atomic initial (front ++ ⟨id, .eval request, reply⟩ :: back) final ↔
      ∃ before, State.Legal Script.atomic initial front before ∧
        let result := request.run before
        reply = result.exit.reply ∧ State.Legal Redis.atomic before result.calls result.store ∧
          State.Legal Script.atomic result.store back final := by
  induction front generalizing initial with
  | nil =>
    constructor
    · rintro ⟨after, h, legal⟩
      have eq : ((request.run initial).exit.reply, (request.run initial).store) = (reply, after) := h
      cases eq
      have agrees : Redis.run initial (request.run initial).schedule =
          ((request.run initial).calls, (request.run initial).store) :=
        eval_agrees request.scope request.program initial 0
      refine ⟨initial, rfl, rfl, ?_, legal⟩
      simpa only [agrees] using run_legal initial (request.run initial).schedule
    · rintro ⟨before, same, eq, _, legal⟩
      change initial = before at same
      subst before
      subst reply
      exact ⟨_, rfl, legal⟩
  | cons op front ih =>
    constructor
    · rintro ⟨next, h, legal⟩
      obtain ⟨before, left, right⟩ := (ih next).mp legal
      exact ⟨before, ⟨next, h, left⟩, right⟩
    · rintro ⟨before, ⟨next, h, left⟩, right⟩
      exact ⟨next, h, (ih next).mpr ⟨before, left, right⟩⟩

theorem two_sets_atomic (store : Store) (scope : Scope)
    (first second x y : Operand scope.keys.length scope.args.length)
    (distinct : first.resolve scope ≠ second.resolve scope) :
    let request : Eval := ⟨scope, .continue .call (.set first x) (.returnCall .call (.set second y))⟩
    ∃ next, Script.atomic store (.eval request) .ok next ∧
      next (first.resolve scope) = some (.string (x.resolve scope)) ∧
      next (second.resolve scope) = some (.string (y.resolve scope)) := by
  refine ⟨(store.write (first.resolve scope) (some (.string (x.resolve scope)))).write
    (second.resolve scope) (some (.string (y.resolve scope))), rfl, ?_, ?_⟩
  · simp [Store.write, distinct]
  · simp [Store.write]

end Silmaril.Proofs.Servers.Redis.Script
