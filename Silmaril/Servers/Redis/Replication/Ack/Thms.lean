module

public import Silmaril.Servers.Redis.Replication.Ack.Defs
import Silmaril.Proofs.Servers.Redis.Replication.Ack.Model

public section

namespace Silmaril.Servers.Redis.Replication.Ack

variable {initial : Store} {c final atCall observed : Config} {history : List Event}
  {request : WaitRequest} {count : Nat}

/-- Erasing ACK traffic and tracked-client annotations preserves the underlying static trace. -/
theorem trace_projects (h : Trace c history final) :
    Replication.Trace c.core (project history) final.core :=
  Proofs.Servers.Redis.Replication.Ack.trace_projects h

/-- An admissible ACK history projects from the same common initial store. -/
theorem admissible_projects (h : Admissible initial history final) :
    Replication.Admissible initial (project history) final.core :=
  trace_projects h

theorem observed_ack_bounds (h : Admissible initial history final) :
    final.observedAck ≤ final.core.applied ∧ final.core.applied ≤ final.core.log.length :=
  Proofs.Servers.Redis.Replication.Ack.observed_ack_bounds h

/-- The target comes from the most recent tracked call that emitted an effect. -/
theorem last_write (h : Admissible initial history final) :
    final.lastWrite = (history.filterMap Event.writeTarget).getLast? :=
  Proofs.Servers.Redis.Replication.Ack.last_write h

/-- An annotated write names its actual call and effect at the exact logical log position. -/
theorem tracked_write_effect {earlier later : List Event}
    {op : State.Op Command Reply} {write : WriteTarget}
    (h : Admissible initial (earlier ++ .tracked op (some write) :: later) final) :
    write.callId = op.id ∧ Effect.ofReply op.req op.resp = some write.effect ∧
      ∃ before, Admissible initial earlier before ∧
        write.offset = before.core.log.length + 1 ∧
        final.core.log[write.offset - 1]? = some write.effect :=
  Proofs.Servers.Redis.Replication.Ack.tracked_write_effect h

/-- At an eligible return cut the result is the observed count, and the request is
satisfied exactly when the result reaches its threshold. -/
theorem wait_reply_spec (h : WaitReply request atCall observed count) :
    count ≤ 1 ∧ (count = 1 ↔ atCall.target ≤ observed.observedAck) ∧
      (count = 0 ↔ observed.observedAck < atCall.target) ∧
      (request.replicas ≤ count ↔ request.replicas = 0 ∨
        (request.replicas = 1 ∧ atCall.target ≤ observed.observedAck)) :=
  Proofs.Servers.Redis.Replication.Ack.wait_reply_spec h

/-- A positive count certifies that the captured log prefix has been applied by the cut. -/
theorem wait_reply_prefix (invoked : Admissible initial history atCall)
    (reply : WaitReply request atCall observed count) (positive : 0 < count) :
    atCall.target ≤ observed.core.applied ∧
      atCall.core.log.take atCall.target <+: observed.core.log.take observed.core.applied ∧
      observed.core.follower = Effect.replay initial (observed.core.log.take observed.core.applied) :=
  Proofs.Servers.Redis.Replication.Ack.wait_reply_prefix invoked reply positive

/-- The applied prefix contains the captured client's own effect at its recorded position. -/
theorem wait_reply_tracked_effect {write : WriteTarget} (invoked : Admissible initial history atCall)
    (tracked : atCall.lastWrite = some write) (reply : WaitReply request atCall observed count)
    (positive : 0 < count) :
    (observed.core.log.take observed.core.applied)[write.offset - 1]? = some write.effect :=
  Proofs.Servers.Redis.Replication.Ack.wait_reply_tracked_effect invoked tracked reply positive

/-- Even at a positive WAIT cut, both compatible fsynced prefixes can end before
a nonempty target. A recovery slice must supply its own persistence evidence. -/
theorem positive_wait_allows_unfsynced (invoked : Admissible initial history atCall)
    (reply : WaitReply request atCall observed count) (positive : 0 < count)
    (nonempty : 0 < atCall.target) :
    atCall.target ≤ observed.core.applied ∧
      ∃ cut : FsyncCut observed, cut.localOffset < atCall.target ∧
        cut.followerOffset < atCall.target ∧ cut.localPrefix = [] ∧ cut.followerPrefix = [] :=
  Proofs.Servers.Redis.Replication.Ack.positive_wait_allows_unfsynced invoked reply positive nonempty

end Silmaril.Servers.Redis.Replication.Ack
