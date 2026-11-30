module

public import Silmaril.Servers.Redis.Replication.Recovery.Defs
import Silmaril.Proofs.Servers.Redis.Replication.Recovery.Model

public section

namespace Silmaril.Servers.Redis.Replication.Recovery

variable {available : Node → Prop} {base : Store} {c final : Config} {history : List Event}

/-- Erasing persistence steps gives the live ACK trace. -/
theorem trace_projects (h : Trace available c history final) :
    Ack.Trace c.ack (project history) final.ack :=
  Proofs.Servers.Redis.Replication.Recovery.trace_projects h

theorem admissible_projects (h : Admissible available base history final) :
    Ack.Admissible base (project history) final.ack := trace_projects h

theorem lift_trace {events : List Ack.Event} {next : Ack.Config}
    (h : Ack.Trace c.ack events next) :
    Trace available c (events.map Event.live) { c with ack := next } :=
  Proofs.Servers.Redis.Replication.Recovery.lift_trace h

/-- The local stable cut is bounded by the log length, and the follower's by its applied count. -/
theorem stable_bounds (h : Admissible available base history final) : final.Bounded :=
  Proofs.Servers.Redis.Replication.Recovery.stable_bounds h

/-- An admissible continuation can only extend a node's stable prefix. -/
theorem trace_stable_growth {earlier : List Event} (start : Admissible available base earlier c)
    (h : Trace available c history final) (node : Node) :
    c.stableOffset node ≤ final.stableOffset node ∧ c.stablePrefix node <+: final.stablePrefix node :=
  Proofs.Servers.Redis.Replication.Recovery.trace_stable_growth start h node

/-- Live calls, delivery, and ACK traffic preserve the stable cuts and their effect lists. -/
theorem live_trace_preserves_stable {earlier : List Event} {events : List Ack.Event}
    (start : Admissible available base earlier c) (h : Trace available c (events.map Event.live) final)
    (node : Node) :
    c.stableOffset node = final.stableOffset node ∧ c.stablePrefix node = final.stablePrefix node :=
  Proofs.Servers.Redis.Replication.Recovery.live_trace_preserves_stable start h node

/-- A restarted node replays exactly its stable cut on top of the surviving common base. -/
theorem restart_replays (h : Admissible available base history c) (node : Node) :
    let recovered := (Cut.restart node).observe base c
    recovered.effects = c.stablePrefix node ∧ recovered.effects.length = c.stableOffset node ∧
      recovered.effects <+: c.ack.core.log.take (c.appliedOffset node) ∧
      recovered.store = Effect.replay base recovered.effects :=
  Proofs.Servers.Redis.Replication.Recovery.restart_replays h node

/-- The replay retains a covered effect at its original zero-based position. -/
theorem recovered_effect_iff (base : Store) (c : Config) (node : Node) (index : Nat)
    (effect : Effect) :
    ((Cut.restart node).observe base c).effects[index]? = some effect ↔
      index < c.stableOffset node ∧ c.ack.core.log[index]? = some effect :=
  Proofs.Servers.Redis.Replication.Recovery.recovered_effect_iff base c node index effect

/-- Live selection observes the follower at its applied cut. -/
theorem selected_follower_replays (h : Admissible available base history c) :
    let selected := Cut.selectFollower.observe base c
    selected.effects = c.ack.core.log.take c.ack.core.applied ∧
      selected.store = Effect.replay base selected.effects :=
  Proofs.Servers.Redis.Replication.Recovery.selected_follower_replays h

end Silmaril.Servers.Redis.Replication.Recovery
