module

public import Silmaril.Servers.Redis.Replication.Recovery.Defs
import Silmaril.Servers.Redis.Replication.Ack.Thms
import Silmaril.Servers.Redis.Replication.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Replication.Recovery

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Replication (Effect)
open Silmaril.Servers.Redis.Replication.Recovery

variable {available : Node → Prop} {base : Store} {c final : Config} {history : List Event}

theorem trace_projects (h : Trace available c history final) :
    Replication.Ack.Trace c.ack (project history) final.ack := by
  induction h with
  | nil => exact .nil _
  | cons step _ ih =>
    cases step with
    | live step => exact .cons step ih
    | fsync => exact ih

theorem lift_trace {events : List Replication.Ack.Event} {next : Replication.Ack.Config}
    (h : Replication.Ack.Trace c.ack events next) :
    Trace available c (events.map Event.live) { c with ack := next } := by
  rcases c with ⟨start, stableOffset⟩
  change Replication.Ack.Trace start events next at h
  induction h with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (.live step) ih

private theorem core_progress {before after : Replication.Config} {event : Replication.Event}
    (h : Replication.Step before event after) :
    before.log <+: after.log ∧ before.applied ≤ after.applied := by
  cases h with
  | primary => exact ⟨⟨_, rfl⟩, Nat.le_refl _⟩
  | followerRead => exact ⟨List.prefix_rfl, Nat.le_refl _⟩
  | deliver => exact ⟨List.prefix_rfl, Nat.le_succ _⟩

private theorem step_progress {event : Event} (h : Step available c event final) (node : Node) :
    c.ack.core.log <+: final.ack.core.log ∧
      c.appliedOffset node ≤ final.appliedOffset node ∧
      c.stableOffset node ≤ final.stableOffset node := by
  cases h with
  | live step =>
    cases step with
    | core step | tracked step _ =>
      obtain ⟨log, applied⟩ := core_progress step
      exact ⟨log, by cases node; exacts [log.length_le, applied], Nat.le_refl _⟩
    | sendAck | receiveAck => exact ⟨List.prefix_rfl, Nat.le_refl _, Nat.le_refl _⟩
  | @fsync site _ _ monotone _ =>
    refine ⟨List.prefix_rfl, Nat.le_refl _, ?_⟩
    by_cases eq : node = site
    · subst node; simpa [Config.setStableOffset] using monotone
    · simp [Config.setStableOffset, eq]

private theorem trace_bounds (h : Trace available c history final) (bounded : c.Bounded) :
    final.Bounded := by
  induction h with
  | nil => exact bounded
  | cons step _ ih =>
    apply ih
    intro node
    cases step with
    | live step =>
      exact (bounded node).trans (step_progress (.live step : Step available _ _ _) node).2.1
    | @fsync site _ _ _ applied =>
      by_cases eq : node = site
      · subst node; simpa [Config.setStableOffset, Config.appliedOffset] using applied
      · simpa [Config.setStableOffset, Config.appliedOffset, eq] using bounded node

theorem stable_bounds (h : Admissible available base history final) : final.Bounded := by
  exact trace_bounds h (fun node => Nat.zero_le _)

private theorem trace_progress (h : Trace available c history final) (node : Node) :
    c.ack.core.log <+: final.ack.core.log ∧ c.stableOffset node ≤ final.stableOffset node := by
  induction h with
  | nil => exact ⟨List.prefix_rfl, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨log, _, stable⟩ := step_progress step node
    exact ⟨log.trans ih.1, stable.trans ih.2⟩

private theorem applied_le_log (h : Replication.Ack.Admissible base (project history) c.ack)
    (node : Node) :
    c.appliedOffset node ≤ c.ack.core.log.length := by
  cases node with
  | primary => exact Nat.le_refl _
  | follower => exact (Replication.Ack.observed_ack_bounds h).2

theorem trace_stable_growth {earlier : List Event} (start : Admissible available base earlier c)
    (h : Trace available c history final) (node : Node) :
    c.stableOffset node ≤ final.stableOffset node ∧ c.stablePrefix node <+: final.stablePrefix node := by
  obtain ⟨⟨suffix, log⟩, stable⟩ := trace_progress h node
  have bound := (stable_bounds start node).trans (applied_le_log (trace_projects start) node)
  refine ⟨stable, ?_⟩
  change c.ack.core.log.take (c.stableOffset node) <+:
    final.ack.core.log.take (final.stableOffset node)
  calc
    c.ack.core.log.take (c.stableOffset node) = final.ack.core.log.take (c.stableOffset node) := by
      rw [← log, List.take_append_of_le_length bound]
    _ <+: final.ack.core.log.take (final.stableOffset node) := List.take_prefix_take_left stable

private theorem live_trace_offset {events : List Replication.Ack.Event}
    (h : Trace available c (events.map Event.live) final) (node : Node) :
    c.stableOffset node = final.stableOffset node := by
  induction events generalizing c with
  | nil => cases h; rfl
  | cons event rest ih =>
    cases h with
    | cons step tail =>
      cases step with
      | live step =>
        rename_i next
        exact ih (c := { c with ack := next }) tail

theorem live_trace_preserves_stable {earlier : List Event} {events : List Replication.Ack.Event}
    (start : Admissible available base earlier c) (h : Trace available c (events.map Event.live) final)
    (node : Node) :
    c.stableOffset node = final.stableOffset node ∧ c.stablePrefix node = final.stablePrefix node := by
  obtain ⟨⟨suffix, log⟩, _⟩ := trace_progress h node
  have offset := live_trace_offset h node
  have bound := (stable_bounds start node).trans (applied_le_log (trace_projects start) node)
  refine ⟨offset, ?_⟩
  change c.ack.core.log.take (c.stableOffset node) = final.ack.core.log.take (final.stableOffset node)
  rw [← log, ← offset, List.take_append_of_le_length bound]

theorem restart_replays (h : Admissible available base history c) (node : Node) :
    let recovered := (Cut.restart node).observe base c
    recovered.effects = c.stablePrefix node ∧ recovered.effects.length = c.stableOffset node ∧
      recovered.effects <+: c.ack.core.log.take (c.appliedOffset node) ∧
      recovered.store = Effect.replay base recovered.effects := by
  have bounded := stable_bounds h node
  exact ⟨rfl, List.length_take_of_le (bounded.trans (applied_le_log (trace_projects h) node)),
    List.take_prefix_take_left bounded, rfl⟩

theorem recovered_effect_iff (base : Store) (c : Config) (node : Node) (index : Nat)
    (effect : Effect) :
    ((Cut.restart node).observe base c).effects[index]? = some effect ↔
      index < c.stableOffset node ∧ c.ack.core.log[index]? = some effect := by
  change (c.ack.core.log.take (c.stableOffset node))[index]? = some effect ↔ _
  rw [List.getElem?_take]
  split <;> simp_all

theorem selected_follower_replays (h : Admissible available base history c) :
    let selected := Cut.selectFollower.observe base c
    selected.effects = c.ack.core.log.take c.ack.core.applied ∧
      selected.store = Effect.replay base selected.effects :=
  ⟨rfl, (Replication.follower_prefix (Replication.Ack.admissible_projects (trace_projects h))).2⟩

end Silmaril.Proofs.Servers.Redis.Replication.Recovery
