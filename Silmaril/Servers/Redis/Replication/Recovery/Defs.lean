module

public import Silmaril.Servers.Redis.Replication.Ack.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Replication.Recovery

inductive Node where
  | primary
  | follower
  deriving DecidableEq, Repr

/-- One live ACK lineage with independent stable effect counts. -/
structure Config where
  ack : Ack.Config
  stableOffset : Node → Nat

/-- The common base is already durable at both nodes. The cuts count effects after it. -/
def Config.init (base : Store) : Config :=
  ⟨Ack.Config.init base, fun _ => 0⟩

def Config.appliedOffset (c : Config) : Node → Nat
  | .primary => c.ack.core.log.length
  | .follower => c.ack.core.applied

def Config.stablePrefix (c : Config) (node : Node) : List Effect :=
  c.ack.core.log.take (c.stableOffset node)

def Config.Bounded (c : Config) : Prop :=
  ∀ node, c.stableOffset node ≤ c.appliedOffset node

def Config.fsyncCut (c : Config) (bounded : c.Bounded) : Ack.FsyncCut c.ack :=
  ⟨c.stableOffset .primary, c.stableOffset .follower, bounded .primary, bounded .follower⟩

def Config.setStableOffset (c : Config) (node : Node) (offset : Nat) : Config :=
  { c with stableOffset := fun site => if site = node then offset else c.stableOffset site }

inductive Event where
  | live (event : Ack.Event)
  /-- A successful flush through fsync of a prefix at one persistence-enabled node. -/
  | fsync (node : Node) (offset : Nat)
  deriving DecidableEq, Repr

def Event.project : Event → Option Ack.Event
  | .live event => some event
  | .fsync .. => none

def project (history : List Event) : List Ack.Event :=
  history.filterMap Event.project

/-- Persistence availability is fixed for the pre-failure history. The fsync step
records successful persistence at the specified node. -/
inductive Step (available : Node → Prop) : Config → Event → Config → Prop where
  | live {c : Config} {next : Ack.Config} {event : Ack.Event}
      (step : Ack.Step c.ack event next) : Step available c (.live event) { c with ack := next }
  | fsync {c : Config} {node : Node} {offset : Nat}
      (enabled : available node) (monotone : c.stableOffset node ≤ offset)
      (applied : offset ≤ c.appliedOffset node) :
      Step available c (.fsync node offset) (c.setStableOffset node offset)

inductive Trace (available : Node → Prop) : Config → List Event → Config → Prop where
  | nil (c : Config) : Trace available c [] c
  | cons {c next final : Config} {event : Event} {rest : List Event} :
      Step available c event next → Trace available next rest final →
        Trace available c (event :: rest) final

def Admissible (available : Node → Prop) (base : Store) (history : List Event)
    (final : Config) : Prop :=
  Trace available (Config.init base) history final

/-- A terminal observation. The effect list records the prefix used by the store. -/
structure Observation where
  effects : List Effect
  store : Store

inductive Cut where
  /-- Observe one node at the common crash/restart cut. Each node uses its own
  stable prefix and the surviving common base. -/
  | restart (node : Node)
  /-- Select the currently live follower with its volatile applied state. -/
  | selectFollower

/-- Both cuts terminate the history. The result carries only the prefix and store. -/
def Cut.observe (base : Store) (c : Config) : Cut → Observation
  | .restart node => ⟨c.stablePrefix node, Effect.replay base (c.stablePrefix node)⟩
  | .selectFollower => ⟨c.ack.core.log.take c.ack.core.applied, c.ack.core.follower⟩

end Silmaril.Servers.Redis.Replication.Recovery
