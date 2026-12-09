module

public import Silmaril.Languages.Python.Core.Control.BoundedFor.Defs
import Silmaril.Proofs.Languages.Python.Core.Control.BoundedFor.Prefix

public section
namespace Silmaril.Languages.Python.Core.Control.BoundedFor

theorem runPrefix_resume {target atom test state error : Type} (ops : Operations target atom test state error)
    (first extra : Nat) (s reached : state) (initial next : Cursor target atom test error)
    (live : runPrefix ops first s initial = (reached, .ok (some next))) :
    runPrefix ops (first + extra) s initial = runPrefix ops extra reached next :=
  Proofs.Core.Control.BoundedFor.resume ops first extra s reached initial next live

theorem settle_loop {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (keep : Bool) (pending : List (Suite target atom test))
    (again next : Suite target atom test) (outer : List (Frame target atom test error)) :
    settle ops s (if keep then .continue_ else .break_) (pending.map Frame.after ++ .iteration again next :: outer) =
      stepTo s (if keep then again else next) outer :=
  Proofs.Core.Control.BoundedFor.settleLoop ops s keep pending again next outer

theorem afterFinally_normal {error : Type} (pending : Completion error) :
    pending.afterFinally .normal = pending := rfl

theorem afterFinally_abrupt {error : Type} (pending current : Completion error) (abrupt : current ≠ .normal) :
    pending.afterFinally current = current := by
  cases current <;> simp_all [Completion.afterFinally]

theorem settle_protected {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (current : Completion error) (cleanup next : Suite target atom test)
    (stack : List (Frame target atom test error)) (eligible : current.refusal? ops.deliverable = none) :
    settle ops reached current (.protecting cleanup next :: stack) =
      stepTo reached cleanup (.cleaning current next :: stack) := by
  simp [settle, eligible]

theorem settle_cleaning {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (pending current : Completion error) (next : Suite target atom test)
    (stack : List (Frame target atom test error)) (eligible : current.refusal? ops.deliverable = none) :
    settle ops reached current (.cleaning pending next :: stack) =
      match pending.afterFinally current with
      | .normal => stepTo reached next stack
      | abrupt => settle ops reached abrupt stack := by
  cases selected : pending.afterFinally current <;> simp [settle, eligible, selected]

theorem settle_refusal {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (reason : error) (stack : List (Frame target atom test error))
    (refused : ops.deliverable reason = false) :
    settle ops reached (.failure reason) stack = (reached, .error reason) := by
  cases stack <;> simp [settle, Completion.refusal?, refused]

theorem recover_normal {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (filter : target) (handler otherwise next : Suite target atom test)
    (stack : List (Frame target atom test error)) :
    settle ops reached .normal (.recovering filter handler otherwise next :: stack) =
      stepTo reached otherwise (.after next :: stack) := by
  simp [settle, Completion.refusal?]

theorem recover_failure {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (reason : error) (filter : target) (handler otherwise next : Suite target atom test)
    (stack : List (Frame target atom test error)) (eligible : ops.deliverable reason = true) :
    settle ops reached (.failure reason) (.recovering filter handler otherwise next :: stack) =
      match ops.matchError reached reason filter with
      | .ok true => stepTo reached handler (.handling reason next :: stack)
      | .ok false => settle ops reached (.failure reason) stack
      | .error replacement => settle ops reached (.failure replacement) stack := by
  cases selected : ops.matchError reached reason filter <;> simp [settle, Completion.refusal?, eligible, selected]
  next decision => cases decision <;> rfl

theorem handler_restores_outer {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (caught : error) (next : Suite target atom test)
    (outer : List (Frame target atom test error)) :
    settle ops reached .normal (.handling caught next :: outer) = stepTo reached next outer := by
  simp [settle, Completion.refusal?]

theorem advance_reraise_in_handler {target atom test state error : Type}
    (ops : Operations target atom test state error) (reached : state) (caught : error)
    (next : Suite target atom test) (outer : List (Frame target atom test error)) :
    advance ops reached ⟨.reraise, .handling caught next :: outer⟩ = settle ops reached (.failure caught) outer := by
  by_cases eligible : ops.deliverable caught <;> simp [advance, activeException?, settle, Completion.refusal?, eligible] <;>
    cases outer <;> simp [settle, Completion.refusal?, eligible]

theorem cutoff_after_handler_step {target atom test state error : Type}
    (ops : Operations target atom test state error) (s reached : state) (action : atom)
    (handler next : Suite target atom test) (caught : error)
    (stack : List (Frame target atom test error)) (executed : ops.perform s action = .ok reached) :
    runPrefix ops 1 s ⟨.step action handler, .handling caught next :: stack⟩ =
      stepTo reached handler (.handling caught next :: stack) := by
  simp [runPrefix, advance, executed, stepTo]

theorem cutoff_in_cleanup {target atom test state error : Type} (ops : Operations target atom test state error)
    (reached : state) (cleanup next : Suite target atom test) (pending : Completion error)
    (stack : List (Frame target atom test error)) :
    runPrefix ops 0 reached ⟨cleanup, .cleaning pending next :: stack⟩ =
      stepTo reached cleanup (.cleaning pending next :: stack) := rfl

theorem cutoff_after_cleanup_step {target atom test state error : Type}
    (ops : Operations target atom test state error) (s reached : state) (action : atom)
    (cleanup next : Suite target atom test) (pending : Completion error)
    (stack : List (Frame target atom test error)) (executed : ops.perform s action = .ok reached) :
    runPrefix ops 1 s ⟨.step action cleanup, .cleaning pending next :: stack⟩ =
      stepTo reached cleanup (.cleaning pending next :: stack) := by
  simp [runPrefix, advance, executed, stepTo]

theorem advance_exhausted {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (binding : target) (body exhausted next : Suite target atom test)
    (stack : List (Frame target atom test error)) :
    advance ops s ⟨.each binding [] body exhausted next, stack⟩ = stepTo s exhausted (.after next :: stack) := rfl

theorem advance_item {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (binding : target) (item : Int) (items : List Int) (body exhausted next : Suite target atom test)
    (stack : List (Frame target atom test error)) :
    advance ops s ⟨.each binding (item :: items) body exhausted next, stack⟩ =
      stepTo (ops.bind s binding item) body (.iteration (.each binding items body exhausted next) next :: stack) := rfl

/-- The iteration frame saves a new guard evaluation, not the old decision. -/
theorem advance_while_true {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test error))
    (guard : ops.decide s condition = .ok true) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ =
      stepTo s body (.iteration (.while_ condition body exhausted next) next :: stack) := by
  simp [advance, guard]

theorem advance_while_false {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test error))
    (guard : ops.decide s condition = .ok false) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ = stepTo s exhausted (.after next :: stack) := by
  simp [advance, guard]

theorem advance_while_error {target atom test state error : Type}
    (ops : Operations target atom test state error) (s : state) (condition : test)
    (body exhausted next : Suite target atom test) (stack : List (Frame target atom test error)) (failure : error)
    (guard : ops.decide s condition = .error failure) :
    advance ops s ⟨.while_ condition body exhausted next, stack⟩ = settle ops s (.failure failure) stack := by
  simp [advance, guard]

end Silmaril.Languages.Python.Core.Control.BoundedFor
