module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Prepared.Defs
public import Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Prepared

public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Prepared

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum

/-- No two inputs for distinct sources can carry the same journal, even if
their sectors or nonces differ. This uses exact playback of encoder output. -/
theorem source_unique {p q : Input} (h : p.undo = q.undo) : p.source = q.source := by
  have left := Playback.run_encode p.encoded Bytes.empty
  rw [h, Playback.run_encode q.encoded] at left
  exact Option.some.inj left.symm

variable {σ : Type} {p : Input} {v : Activation.Observations σ}
    {host : Input → Rollback.Op → StateM σ Bool} {start locked staged active : σ}

/-- The wrapped controller never turns a negative reply into a positive one. -/
theorem ack_iff (op : Rollback.Op) (s : σ) :
    (perform p v host op s).1 = true ↔
      (host p op s).1 = true ∧ (op = .checkSource → v.database s = p.source) := by
  by_cases h : op = .checkSource <;> simp [perform, h]

/-- After a positive lock reply, matching bytes preserve the raw run exactly.
Stale bytes stop at comparison with the post-call state even if the host said yes. -/
theorem run_locked (lock : host p .lock start = (true, locked)) :
    run p v host start =
      if v.database locked = p.source then Rollback.run (host p) start
      else (.error .checkSource, (host p .checkSource locked).2) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Prepared.run_locked lock

/-- No separate encoder premise. The other host effects are still external. -/
theorem activated (e : Activation.Effects v (perform p v host) p.source p.undo)
    (h : Rollback.execute (perform p v host) Rollback.stage start = (.ok (), staged))
    (ack : perform p v host .activate staged = (true, active)) :
    v.held active ∧ v.database active = p.source ∧ v.journal active = some p.undo ∧
      Undo.encode? (v.database (host p .lock start).2) p.sector p.nonce = v.journal active :=
  Activation.activated (perform := perform p v host) e p.encoded h ack

/-- Intact bytes and successful abstract playback remain explicit premises. -/
theorem restored (e : Activation.Effects v (perform p v host) p.source p.undo)
    (h : Rollback.execute (perform p v host) Rollback.stage start = (.ok (), staged))
    (ack : perform p v host .activate staged = (true, active))
    {observed working result : Bytes} (intact : v.journal active = some observed)
    (played : Playback.run? observed working = some result) :
    result = v.database (host p .lock start).2 :=
  Activation.restored (perform := perform p v host) e p.encoded h ack intact played

end Silmaril.Machine.SQLite.Spec.Vacuum.Prepared
