module

public import Silmaril.Servers.Redis.Script.Defs
import Silmaril.Proofs.Servers.Redis.Script.Basic

public section

namespace Silmaril.Servers.Redis.Script

/-- The elaborated sequence of reached calls replays in the five-command core with the
same raw replies, call IDs and entire final store. -/
theorem eval_agrees (scope : Scope) (program : Program scope.keys.length scope.args.length)
    (store : Store) (id : Nat) :
    let result := program.eval scope store id
    Redis.run store result.schedule = (result.calls, result.store) :=
  Proofs.Servers.Redis.Script.eval_agrees scope program store id

/-- A raising run ends on a failed handler. Its entire final store comes from replaying
all calls before that failure. -/
theorem eval_raised_prefix (scope : Scope) (program : Program scope.keys.length scope.args.length)
    (store : Store) (id : Nat) (reason : ExecutionError) :
    let result := program.eval scope store id
    result.exit = .raised reason → ∃ front lastId command,
      result.schedule = front ++ [(lastId, command)] ∧
      (Redis.run store front).2 = result.store ∧
      step result.store command = (.error reason, result.store) :=
  Proofs.Servers.Redis.Script.eval_raised_prefix scope program store id reason

/-- At any reached call site, an unhandled execution error returns the store at that site,
including all earlier writes, and discards the entire continuation. -/
theorem call_error_stops (scope : Scope) (command : CommandExpr scope.keys.length scope.args.length)
    (next : Program scope.keys.length scope.args.length) (store after : Store) (id : Nat)
    (reason : ExecutionError) (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.continue .call command next).eval scope store id =
      ⟨.raised reason, [⟨id, command.resolve scope, .error reason⟩], store⟩ :=
  Proofs.Servers.Redis.Script.call_error_stops scope command next store after id reason failed

/-- A protected call can discard its error value and execute the continuation with all
writes up to that point visible. -/
theorem pcall_error_continues (scope : Scope)
    (command : CommandExpr scope.keys.length scope.args.length)
    (next : Program scope.keys.length scope.args.length) (store after : Store) (id : Nat)
    (reason : ExecutionError) (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.continue .pcall command next).eval scope store id =
      { next.eval scope store (id + 1) with
        calls := ⟨id, command.resolve scope, .error reason⟩ :: (next.eval scope store (id + 1)).calls } :=
  Proofs.Servers.Redis.Script.pcall_error_continues scope command next store after id reason failed

/-- A protected call returning an error table takes the explicit error continuation. -/
theorem pcall_error_branch (scope : Scope)
    (command : CommandExpr scope.keys.length scope.args.length)
    (onError onSuccess : Program scope.keys.length scope.args.length)
    (store after : Store) (id : Nat) (reason : ExecutionError)
    (failed : step store (command.resolve scope) = (.error reason, after)) :
    (Program.ifError command onError onSuccess).eval scope store id =
      { onError.eval scope store (id + 1) with
        calls := ⟨id, command.resolve scope, .error reason⟩ ::
          (onError.eval scope store (id + 1)).calls } :=
  Proofs.Servers.Redis.Script.pcall_error_branch scope command onError onSuccess store after id reason failed

/-- In any legal external schedule, EVAL runs its entire inner core sequence between the
store after the external prefix and the store before the external suffix. -/
theorem legal_eval_iff (initial final : Store) (front back : List (State.Op Action Reply))
    (id : Nat) (request : Eval) (reply : Reply) :
    State.Legal Script.atomic initial (front ++ ⟨id, .eval request, reply⟩ :: back) final ↔
      ∃ before, State.Legal Script.atomic initial front before ∧
        let result := request.run before
        reply = result.exit.reply ∧ State.Legal Redis.atomic before result.calls result.store ∧
          State.Legal Script.atomic result.store back final :=
  Proofs.Servers.Redis.Script.legal_eval_iff initial final front back id request reply

/-- A successful script can publish two distinct key updates in one outer transition. -/
theorem two_sets_atomic (store : Store) (scope : Scope)
    (first second x y : Operand scope.keys.length scope.args.length)
    (distinct : first.resolve scope ≠ second.resolve scope) :
    let request : Eval := ⟨scope, .continue .call (.set first x) (.returnCall .call (.set second y))⟩
    ∃ next, Script.atomic store (.eval request) .ok next ∧
      next (first.resolve scope) = some (.string (x.resolve scope)) ∧
      next (second.resolve scope) = some (.string (y.resolve scope)) :=
  Proofs.Servers.Redis.Script.two_sets_atomic store scope first second x y distinct

end Silmaril.Servers.Redis.Script
