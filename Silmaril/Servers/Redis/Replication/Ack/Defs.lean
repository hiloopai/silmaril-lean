module

public import Silmaril.Servers.Redis.Replication.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Replication.Ack

/-- The tracked client's stream-advancing call and its effect. The end offset is the
logical effect count after the call; the effect itself is at index `offset - 1`. -/
structure WriteTarget where
  callId : Nat
  offset : Nat
  effect : Effect
  deriving DecidableEq, Repr

def WriteTarget.ofCall (op : State.Op Command Reply) (logLength : Nat) : Option WriteTarget :=
  (Effect.ofReply op.req op.resp).map (WriteTarget.mk op.id (logLength + 1))

/-- One stable lineage with one online read-only follower and one tracked client.
At most one sampled ACK is in flight. -/
structure Config where
  core : Replication.Config
  lastWrite : Option WriteTarget
  pendingAck : Option Nat
  observedAck : Nat

def Config.init (store : Store) : Config :=
  ⟨Replication.Config.init store, none, none, 0⟩

def Config.target (c : Config) : Nat :=
  (c.lastWrite.map WriteTarget.offset).getD 0

/-- A core event uses the untracked client for primary calls. A tracked call has the
same core semantics and carries its write target when it emits an effect. -/
inductive Event where
  | core (event : Replication.Event)
  | tracked (op : State.Op Command Reply) (write : Option WriteTarget)
  | sendAck (offset : Nat)
  | receiveAck (offset : Nat)
  deriving DecidableEq, Repr

def Event.project : Event → Option Replication.Event
  | .core event => some event
  | .tracked op _ => some (.primary op)
  | .sendAck _ | .receiveAck _ => none

def Event.writeTarget : Event → Option WriteTarget
  | .tracked _ write => write
  | _ => none

def project (history : List Event) : List Replication.Event :=
  history.filterMap Event.project

inductive Step : Config → Event → Config → Prop where
  | core {c : Config} {next : Replication.Config} {event : Replication.Event}
      (step : Replication.Step c.core event next) :
      Step c (.core event) { c with core := next }
  | tracked {c : Config} {next : Replication.Config} {op : State.Op Command Reply}
      {write : Option WriteTarget} (step : Replication.Step c.core (.primary op) next)
      (captured : WriteTarget.ofCall op c.core.log.length = write) :
      Step c (.tracked op write) { c with core := next, lastWrite := write.or c.lastWrite }
  | sendAck {c : Config} (available : c.pendingAck = none) :
      Step c (.sendAck c.core.applied) { c with pendingAck := some c.core.applied }
  | receiveAck {c : Config} {offset : Nat} (sampled : c.pendingAck = some offset) :
      Step c (.receiveAck offset)
        { c with pendingAck := none, observedAck := max c.observedAck offset }

inductive Trace : Config → List Event → Config → Prop where
  | nil (c : Config) : Trace c [] c
  | cons {c next final : Config} {event : Event} {rest : List Event} :
      Step c event next → Trace next rest final → Trace c (event :: rest) final

def Admissible (initial : Store) (history : List Event) (final : Config) : Prop :=
  Trace (Config.init initial) history final

/-- The single online follower counts when its recorded ACK reaches the captured target.
In particular the initialized ACK of zero suffices for the empty target. -/
def ackCount (c : Config) (target : Nat) : Nat :=
  if target ≤ c.observedAck then 1 else 0

/-- Typed, nonnegative WAIT arguments and the caller's blocking context. -/
structure WaitRequest where
  replicas : Nat
  timeoutMs : Nat
  canBlock : Bool

/-- A WAIT reply observation at an eligible cut. The invocation state supplies the
captured target. At a timeout cut, elapsed time and the intervening trace are inputs.
The tracked connection issues no intervening calls. These cuts leave scheduling,
ordinary ACK-triggered wakeup, and the choice of which handler ran to another model. -/
inductive WaitReply (request : WaitRequest) : Config → Config → Nat → Prop where
  | immediate {c : Config}
      (eligible : request.replicas ≤ ackCount c c.target ∨ request.canBlock = false) :
      WaitReply request c c (ackCount c c.target)
  | timeout {atCall observed : Config} {between : List Event} {elapsedMs : Nat}
      (blocking : request.canBlock = true)
      (initialShortfall : ackCount atCall atCall.target < request.replicas)
      (finite : 0 < request.timeoutMs) (expired : request.timeoutMs < elapsedMs)
      (trace : Trace atCall between observed)
      (idle : ∀ op write, Event.tracked op write ∉ between) :
      WaitReply request atCall observed (ackCount observed atCall.target)

/-- Input for a future prefix-based recovery slice. The two fsync offsets require
separate local and follower evidence for WAITAOF. The bounds express compatibility
with a volatile cut in the same lineage. -/
structure FsyncCut (c : Config) where
  localOffset : Nat
  followerOffset : Nat
  localBound : localOffset ≤ c.core.log.length
  followerBound : followerOffset ≤ c.core.applied

def FsyncCut.localPrefix {c : Config} (cut : FsyncCut c) : List Effect :=
  c.core.log.take cut.localOffset

def FsyncCut.followerPrefix {c : Config} (cut : FsyncCut c) : List Effect :=
  c.core.log.take cut.followerOffset

end Silmaril.Servers.Redis.Replication.Ack

end
