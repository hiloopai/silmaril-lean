module

public import Silmaril.Machine.SQLite.Session.Publication.Defs

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Publication

variable {m : Type → Type} [Monad m] [LawfulMonad m] {σ α : Type}

/-- On either normal return the observer receives the acknowledgment before
the caller can handle the result. This bind equation assumes no termination. -/
theorem Publisher.persistWith_observed_bind (p : Publisher m)
    (before : m (String × Option ByteArray)) (observe : Observation → m Unit)
    (bytesOf : σ → ByteArray) (snapshot : σ) (k : Except NotPublished Unit → m α) :
    ((p.observed before observe).persistWith bytesOf snapshot >>= k) = (do
      let (path, baseline) ← before
      observe (.attempt ⟨path, baseline, bytesOf snapshot⟩)
      let reply ← p.publish (bytesOf snapshot)
      observe (.ack reply)
      k reply.result) := by
  simp [Publisher.persistWith, Publisher.observed, bind_assoc]

theorem Publisher.observed_silent (p : Publisher m) (path : String)
    (baseline : Option ByteArray) (bytes : ByteArray) :
    (p.observed (pure (path, baseline)) (fun _ => pure ())).publish bytes =
      p.publish bytes := by
  simp [Publisher.observed]

end Silmaril.Machine.SQLite.Session.Publication
