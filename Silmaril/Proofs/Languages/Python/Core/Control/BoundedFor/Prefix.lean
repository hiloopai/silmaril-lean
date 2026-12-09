module

public import Silmaril.Languages.Python.Core.Control.BoundedFor.Defs

public section
namespace Silmaril.Languages.Python.Proofs.Core.Control.BoundedFor

open Silmaril.Languages.Python.Core.Control.BoundedFor

/-- A live transition consumes one step; resuming the cursor appends fuel
without restaging guards, actions or the target assignment. -/
theorem resume {target atom test state error : Type} (ops : Operations target atom test state error)
    (first extra : Nat) (s reached : state) (initial next : Cursor target atom test error)
    (live : runPrefix ops first s initial = (reached, .ok (some next))) :
    runPrefix ops (first + extra) s initial = runPrefix ops extra reached next := by
  induction first generalizing s initial with
  | zero =>
    simp [runPrefix] at live
    obtain ⟨rfl, rfl⟩ := live
    rw [Nat.zero_add]
  | succ first ih =>
    rcases step : advance ops s initial with ⟨current, result⟩
    cases result with
    | error error => simp [runPrefix, step] at live
    | ok result =>
      cases result with
      | none => simp [runPrefix, step] at live
      | some currentCursor =>
        rw [runPrefix, step] at live
        rw [Nat.succ_add, runPrefix, step]
        exact ih _ _ live

/-- Condition arms above a loop are abandoned; frames below the first
iteration frame are untouched. In particular an inner exit does not unwind
the outer loop or accidentally run the inner exhaustion suite. -/
theorem settleLoop {target atom test state error : Type} (ops : Operations target atom test state error)
    (s : state) (keep : Bool) (pending : List (Suite target atom test))
    (again next : Suite target atom test) (outer : List (Frame target atom test error)) :
    settle ops s (if keep then .continue_ else .break_) (pending.map Frame.after ++ .iteration again next :: outer) =
      stepTo s (if keep then again else next) outer := by
  cases keep <;> induction pending with
  | nil => rfl
  | cons statement rest ih => exact ih

end Silmaril.Languages.Python.Proofs.Core.Control.BoundedFor
