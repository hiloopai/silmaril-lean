module

public import Silmaril.Machine.SQLite.Session.Savepoint.Thms
public import Silmaril.Machine.SQLite.Session.Publication.Model.Thms

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Publication

open Savepoint

private theorem gate_eq {m : Type → Type} [Monad m] {ε σ : Type}
    (candidate : σ) (persist : σ → m (Except ε Unit)) :
    (Plan.persist candidate).publish persist =
      (persist candidate >>= fun r => pure (r.map (fun _ => ⟨candidate, .idle⟩))) := by
  apply congrArg (fun k => persist candidate >>= k)
  funext r
  cases r <;> rfl

/-- Every normal acknowledgment reaches the observer before the continuation
of the savepoint gate. This covers refusal handlers that immediately retry. -/
theorem Publisher.gate_observed_bind {m : Type → Type} [Monad m] [LawfulMonad m]
    {σ α : Type} (p : Publisher m) (before : m (String × Option ByteArray))
    (observe : Observation → m Unit) (bytesOf : σ → ByteArray) (candidate : σ)
    (k : Except NotPublished (State σ) → m α) :
    ((Plan.persist candidate).publish ((p.observed before observe).persistWith bytesOf) >>= k) =
      (do
        let (path, baseline) ← before
        observe (.attempt ⟨path, baseline, bytesOf candidate⟩)
        let reply ← p.publish (bytesOf candidate)
        observe (.ack reply)
        k (reply.result.map (fun _ => ⟨candidate, .idle⟩))) := by
  simp [gate_eq, Publisher.persistWith_observed_bind]

namespace Model

variable {σ : Type} (s : World) (bytesOf : σ → ByteArray)

/-- Local decisions leave the entire publication world alone, including
the script and the observation log. -/
theorem gate_local (next : State σ) :
    ((Plan.local next).publish (publisher.persistWith bytesOf)).run s = (.ok next, s) := rfl

/-- On refusal the gate gives no new session back. The world still records
the attempted publication and its acknowledgment. -/
theorem gate_persist (candidate : σ) :
    ((Plan.persist candidate).publish (publisher.persistWith bytesOf)).run s =
      (s.reply.result.map (fun _ => ⟨candidate, .idle⟩),
       ((publisher.publish (bytesOf candidate)).run s).2) := by
  simp [Plan.publish, StateT.run_bind, run_persistWith]
  cases s.reply <;> rfl

end Model
end Silmaril.Machine.SQLite.Session.Publication
