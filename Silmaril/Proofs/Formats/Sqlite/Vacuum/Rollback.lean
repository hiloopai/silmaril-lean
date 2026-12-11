module

public import Silmaril.Formats.Sqlite.Vacuum.Rollback.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback

open Silmaril.Formats.Sqlite.Vacuum.Rollback

theorem execute_append {m : Type → Type} [Monad m] [LawfulMonad m] (perform : Op → m Bool) (xs ys : List Op) :
    execute perform (xs ++ ys) = (do
      match ← execute perform xs with
      | .error op => pure (.error op)
      | .ok () => execute perform ys) := by
  induction xs with
  | nil => simp [execute]
  | cons op xs ih =>
    simp only [List.cons_append, execute, bind_assoc]
    congr 1
    funext ok
    cases ok <;> simp [ih]

theorem execute_ok (reply : Op → Bool) (ops : List Op) :
    execute (m := Id) reply ops = .ok () ↔ ∀ op ∈ ops, reply op = true := by
  induction ops with
  | nil => simp [execute]; rfl
  | cons op ops ih =>
    change (if reply op then execute (m := Id) reply ops else .error op) = .ok () ↔ _
    cases h : reply op <;> simp [h, ih]

end Silmaril.Proofs.Formats.Sqlite.Vacuum.Rollback
