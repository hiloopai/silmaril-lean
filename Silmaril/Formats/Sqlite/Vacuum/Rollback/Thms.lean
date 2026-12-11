module

public import Silmaril.Formats.Sqlite.Vacuum.Rollback.Defs
import Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback

public section
namespace Silmaril.Formats.Sqlite.Vacuum.Rollback

/-- At any cut in the schedule, an error from the prefix is returned
unchanged. Only a successful prefix invokes the suffix. -/
theorem run_split {m : Type → Type} [Monad m] [LawfulMonad m] (perform : Op → m Bool)
    (xs ys : List Op) (cut : schedule = xs ++ ys) :
    run perform = (do
      match ← execute perform xs with
      | .error op => pure (.error op)
      | .ok () => execute perform ys) := by
  unfold run
  rw [cut]
  exact Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback.execute_append perform xs ys

/-- Acknowledgement model. This says nothing about whether a system
call or a storage device actually honors the backend contract. -/
theorem run_ok (reply : Op → Bool) :
    run (m := Id) reply = .ok () ↔ ∀ op ∈ schedule, reply op = true :=
  Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback.execute_ok reply schedule

/-- The first unacknowledged operation identifies the failure in the
pure reply model, regardless of the remaining replies. -/
theorem run_stops (reply : Op → Bool) (before after : List Op) (op : Op)
    (cut : schedule = before ++ op :: after) (ack : ∀ x ∈ before, reply x = true)
    (failed : reply op = false) : run (m := Id) reply = .error op := by
  rw [run_split (m := Id) reply _ _ cut,
    (Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback.execute_ok reply before).mpr ack]
  change (if reply op then execute (m := Id) reply after else .error op) = .error op
  simp [failed]

end Silmaril.Formats.Sqlite.Vacuum.Rollback
