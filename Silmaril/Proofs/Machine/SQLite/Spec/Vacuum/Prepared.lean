module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Defs

public section
namespace Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Prepared

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum
open Silmaril.Machine.SQLite.Spec.Vacuum Silmaril.Machine.SQLite.Spec.Vacuum.Prepared

variable {σ : Type} {p : Input} {v : Activation.Observations σ}
    {host : Input → Rollback.Op → StateM σ Bool} {start locked : σ}

private theorem suffix_eq (ops : List Rollback.Op) (noCheck : .checkSource ∉ ops) :
    Rollback.execute (perform p v host) ops = Rollback.execute (host p) ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.mem_cons, not_or] at noCheck
    have eq : perform p v host op = host p op := by
      funext s
      simp [perform, Ne.symm noCheck.1]
    rw [Rollback.execute, Rollback.execute, ih noCheck.2, eq]

theorem run_locked (lock : host p .lock start = (true, locked)) :
    run p v host start =
      if v.database locked = p.source then Rollback.run (host p) start
      else (.error .checkSource, (host p .checkSource locked).2) := by
  let tail := Rollback.schedule.drop 2
  have suffix := suffix_eq (p := p) (v := v) (host := host) tail (by decide)
  have cut : Rollback.schedule = .lock :: .checkSource :: tail := rfl
  simp only [run, Rollback.run, cut, Rollback.execute, suffix]
  rcases ack : host p .checkSource locked with ⟨ok, t⟩
  cases ok <;> by_cases same : v.database locked = p.source <;>
    simp [bind, StateT.bind, pure, StateT.pure, perform, lock, ack, same]

end Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Prepared
