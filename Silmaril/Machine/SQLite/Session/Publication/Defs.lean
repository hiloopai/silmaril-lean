module

/-! # Whole-image publication for one connected SQLite session

The caller supplies the exact bytes it has already checked. This interface
knows no codec, page size or SQL profile. Publication is a distinct operation
with no byte-write fallback. The record alone does not establish its laws.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Publication

/-- A definite failure to install. Keep the primary and any cleanup diagnostic. -/
structure NotPublished where
  detail : String
  deriving DecidableEq

def NotPublished.diagnostic (e : NotPublished) : String :=
  "publication failed: " ++ e.detail

/-- Only normal, definitive returns. An interrupted or indeterminate call
must escape through the ambient effect without a refusal acknowledgment. -/
inductive Ack where
  | installed
  | refused (reason : NotPublished)
  deriving DecidableEq

def Ack.result : Ack → Except NotPublished Unit
  | .installed => .ok ()
  | .refused e => .error e

/-- The baseline is the last image acknowledged by this connection (initially
the image at open). It can differ from the current target. Absence and an
empty image are distinct. Host freshness tokens stay private. -/
structure Attempt where
  path : String
  baseline : Option ByteArray
  candidate : ByteArray
  deriving DecidableEq

/-- Byte-view law for a completed call under exclusive access. It concerns
the target and connection baseline only. A host may have other effects such
as leaving a staging file. No claim is made about concurrent writers. -/
def Ack.Valid (reply : Ack) (request : Attempt)
    (targetAtEntry targetAfter baselineAfter : Option ByteArray) : Prop :=
  match reply with
  | .installed => targetAtEntry = request.baseline ∧
      targetAfter = some request.candidate ∧ baselineAfter = targetAfter
  | .refused _ => targetAfter = targetAtEntry ∧ baselineAfter = request.baseline

/-- Storage observations for a serial caller. Frame identity, lifecycle and
wire output belong to the caller. An attempt by itself establishes no outcome. -/
inductive Observation where
  | attempt (request : Attempt)
  | ack (reply : Ack)
  deriving DecidableEq

/-- Bound to one target. Installation replaces the entire image and advances
the baseline. Refusal preserves the target at entry and the old baseline.
An implementation must state its access and host assumptions separately. -/
structure Publisher (m : Type → Type) where
  publish : ByteArray → m Ack

variable {m : Type → Type} [Monad m] {σ : Type}

/-- Callback for the session's publication gate. No re-encoding at commit. -/
def Publisher.persistWith (p : Publisher m) (bytesOf : σ → ByteArray) (snapshot : σ) :
    m (Except NotPublished Unit) := do
  return (← p.publish (bytesOf snapshot)).result

/-- Optional instrumentation. Read the bound name and baseline without
reopening the target. The observer must leave the connection alone. Completion
requires all effects to return. Failure of the observer after installation
cannot undo the installation. -/
def Publisher.observed (p : Publisher m) (before : m (String × Option ByteArray))
    (observe : Observation → m Unit) : Publisher m where
  publish bytes := do
    let (path, baseline) ← before
    observe (.attempt ⟨path, baseline, bytes⟩)
    let reply ← p.publish bytes
    observe (.ack reply)
    return reply

end Silmaril.Machine.SQLite.Session.Publication
