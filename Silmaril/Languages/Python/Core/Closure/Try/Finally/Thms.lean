module

public import Silmaril.Languages.Python.Core.Closure.Try.Finally.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Try.Finally.Projection

public section
namespace Silmaril.Languages.Python.Core.Closure.Try.Finally

variable {layout : Layout} {first second operand read : Type}
  {left : Operations layout first operand read} {right : Operations layout second operand read}
  {project : first → second} {leftGlobal : first → String → Value → first}
  {rightGlobal : second → String → Value → second}

theorem advance_project
    (eval : ∀ env input, mapReached project (left.eval env input) = right.eval (project env) input)
    (heaps : ∀ env, left.heap env = right.heap (project env))
    (write : ∀ env slot value, (left.write env slot value).map project = right.write (project env) slot value)
    (globals : ∀ env name value, project (leftGlobal env name value) = rightGlobal (project env) name value)
    (acquire : ∀ env value, mapReached project (left.acquireIteration env value) = right.acquireIteration (project env) value)
    (next : ∀ env value, mapReached project (left.nextIteration env value) = right.nextIteration (project env) value)
    (env : first) (cursor : Cursor layout operand) :
    mapReached project (advance left leftGlobal env cursor) = advance right rightGlobal (project env) cursor :=
  Proofs.Languages.Python.Core.Closure.Try.Finally.advance_project eval heaps write globals acquire next env cursor

theorem save_return (ops : Operations layout first operand read)
    (put : first → String → Value → first) (before reached : first) (source : operand) (value : Value)
    (tail cleanup : List (Step layout operand)) (read : ops.eval before source = .ok value reached) :
    advance ops put before (.inBody (.ret source :: tail) cleanup) =
      .ok (.inr (.inCleanup (.ok (some value)) cleanup)) reached := by
  simp [advance, advanceSuite, Cursor.actions, read, route, routeExit, routeExit.routeRoot]

theorem restore_return (ops : Operations layout first operand read)
    (put : first → String → Value → first) (reached : first) (value : Value) :
    advance ops put reached (.inCleanup (.ok (some value)) []) = .ok (.inl (some value)) reached := rfl

theorem replace_completion (ops : Operations layout first operand read)
    (put : first → String → Value → first) (before reached : first) (source : operand)
    (value : Value) (pending : Completion) (tail : List (Step layout operand))
    (read : ops.eval before source = .ok value reached) :
    advance ops put before (.inCleanup pending (.ret source :: tail)) = .ok (.inl (some value)) reached := by
  simp [advance, advanceSuite, Cursor.actions, read, route, routeExit, routeExit.routeRoot, adjudicate]

theorem keep_pending_after_store (ops : Operations layout first operand read)
    (put : first → String → Value → first) (before reached : first) (source : operand) (value : Value)
    (name : String) (pending : Completion) (tail : List (Step layout operand))
    (read : ops.eval before source = .ok value reached) :
    advance ops put before (.inCleanup pending (.storeGlobal name source :: tail)) =
      .ok (.inr (.inCleanup pending tail)) (put reached name value) := by
  simp [advance, advanceSuite, Cursor.actions, Cursor.resume, read]

theorem body_error_enters_cleanup (reached : first) (error : RuntimeError)
    (body cleanup : List (Step layout operand)) :
    onFailure (.inBody body cleanup) reached (.defined error) =
      .ok (.inr (.inCleanup (.error error) cleanup)) reached := rfl

theorem cleanup_error_replaces (reached : first) (error : RuntimeError) (pending : Completion)
    (cleanup : List (Step layout operand)) :
    onFailure (.inCleanup pending cleanup) reached (.defined error) = .error (.defined error) reached := rfl

theorem fault_not_cleanup (cursor : Cursor layout operand) (reached : first) (fault : Failure)
    (outside : ∀ error, fault ≠ .defined error) : onFailure cursor reached fault = .error fault reached := by
  cases fault <;> simp_all [onFailure]

theorem recover_normal_enters_else (ops : Operations layout first operand read)
    (put : first → String → Value → first) (reached : first) (handler otherwise : List (Step layout operand)) :
    advance ops put reached (.inRecover [] handler otherwise) = .ok (.inr (.inElse otherwise)) reached := rfl

theorem recover_error_enters_handler (reached : first) (error : RuntimeError)
    (body handler otherwise : List (Step layout operand)) :
    onFailure (.inRecover body handler otherwise) reached (.defined error) =
      .ok (.inr (.inHandler error handler)) reached := rfl

theorem recover_return_skips_else (ops : Operations layout first operand read)
    (put : first → String → Value → first) (before reached : first) (source : operand) (value : Value)
    (tail handler otherwise : List (Step layout operand)) (loaded : ops.eval before source = .ok value reached) :
    advance ops put before (.inRecover (.ret source :: tail) handler otherwise) =
      .ok (.inl (some value)) reached := by simp [advance, advanceSuite, Cursor.actions, loaded, route, routeExit, routeExit.routeRoot]

theorem handler_completion_clears_active (ops : Operations layout first operand read)
    (put : first → String → Value → first) (reached : first) (active : RuntimeError) :
    advance ops put reached (.inHandler active []) = .ok (.inl none) reached := rfl

theorem handler_reraise (ops : Operations layout first operand read)
    (put : first → String → Value → first) (reached : first) (active : RuntimeError)
    (tail : List (Step layout operand)) :
    advance ops put reached (.inHandler active (.action .reraise :: tail)) =
      .error (.defined active) reached := rfl

theorem else_failure_escapes (reached : first) (error : RuntimeError) (tail : List (Step layout operand)) :
    onFailure (.inElse tail) reached (.defined error) = .error (.defined error) reached := rfl

end Silmaril.Languages.Python.Core.Closure.Try.Finally
