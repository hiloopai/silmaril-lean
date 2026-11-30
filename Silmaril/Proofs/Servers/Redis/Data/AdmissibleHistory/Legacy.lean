module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs
public import Silmaril.Servers.Redis.Data.Sequential.Thms
public import Silmaril.Servers.Redis.Thms
import Mathlib.Data.List.Perm.Basic

public section

namespace Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory

open Silmaril.Servers Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Data
open Silmaril.Servers.Redis.Data.AdmissibleHistory

private theorem valid_map_iff (history : Redis.History) :
    Redis.History.Valid (history.map (Invocation.map embedLegacyCommand)) ↔ history.Valid := by
  simp [Redis.History.Valid, Invocation.map, List.map_map, List.flatMap_map, Function.comp_def]

private theorem clientOrder_map_iff (order : Redis.History) :
    (order.map (Invocation.map embedLegacyCommand)).Pairwise
      (fun first second => ¬ second.ClientBefore first) ↔
      order.Pairwise (fun first second => ¬ second.ClientBefore first) := by
  simp [Invocation.ClientBefore, Invocation.map, List.pairwise_map]

private theorem scOrder_map {history order : Redis.History} (h : SCOrder history order) :
    SCOrder (history.map (Invocation.map embedLegacyCommand))
      (order.map (Invocation.map embedLegacyCommand)) :=
  ⟨(valid_map_iff history).mpr h.1, h.2.1.map _, (clientOrder_map_iff order).mpr h.2.2⟩

private theorem scOrder_unmap {history : Redis.History}
    {lifted : Redis.History Data.Sequential.Request}
    (h : SCOrder (history.map (Invocation.map embedLegacyCommand)) lifted) :
    ∃ order, SCOrder history order ∧ lifted = order.map (Invocation.map embedLegacyCommand) := by
  have splitPerm := congrFun
    (congrFun (List.eq_map_comp_perm (Invocation.map embedLegacyCommand)) lifted) history
  have perm := (Iff.of_eq splitPerm).mpr h.2.1
  obtain ⟨order, rfl, perm⟩ := perm
  exact ⟨order, ⟨(valid_map_iff history).mp h.1, perm, (clientOrder_map_iff order).mp h.2.2⟩, rfl⟩

private theorem schedule_map (order : Redis.History) :
    Redis.History.schedule (order.map (Invocation.map embedLegacyCommand)) =
      Data.Sequential.mapSchedule Data.Sequential.ofData (Legacy.embedSchedule order.schedule) := by
  simp [Redis.History.schedule, Invocation.map, embedLegacyCommand, Data.Sequential.mapSchedule,
    Legacy.embedSchedule, List.map_map, Function.comp_def]

private theorem occurrences_embed (outcome : Redis.Observation) :
    (embedLegacyObservation outcome).1.map (fun op => (op.id, op.req)) =
      Data.Sequential.mapSchedule Data.Sequential.ofData
        (Legacy.embedSchedule (outcome.1.map (fun op => (op.id, op.req)))) := by
  simp [embedLegacyObservation, Data.Sequential.mapObservation, Data.Sequential.mapSchedule,
    Legacy.embedObservation, Legacy.embedSchedule, State.Op.map, List.map_map, Function.comp_def]

private theorem matches_embed_iff (reply : Nat → Redis.Reply) (outcome : Redis.Observation) :
    MatchesReplies (Legacy.embedReply ∘ reply) (embedLegacyObservation outcome).1 ↔
      MatchesReplies reply outcome.1 := by
  simp only [MatchesReplies, embedLegacyObservation, Data.Sequential.mapObservation,
    Legacy.embedObservation, List.forall_mem_map, State.Op.map, id_eq, Function.comp_apply,
    Legacy.embedReply_injective.eq_iff]

private theorem run_iff_legal {S R P : Type} {step : S → R → P × S}
    {initial final : S} {log : List (State.Op R P)} :
    runSchedule step initial (log.map (fun op => (op.id, op.req))) = (log, final) ↔
      State.Legal (State.Atomic.ofFun step) initial log final := by
  induction log generalizing initial with
  | nil => simp [runSchedule, State.Legal]
  | cons op rest ih =>
    cases he : step initial op.req with
    | mk reply next =>
      cases op
      simp_all [runSchedule, State.Legal, State.Atomic.ofFun, and_assoc]
      intro _
      exact ⟨fun ⟨logEq, storeEq⟩ => ih.mp (Prod.ext logEq storeEq),
        fun h => let eq := ih.mpr h; ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩⟩

theorem legacy_iff (limits : Limits) (initial : Redis.Store) (history : Redis.History)
    (reply : Nat → Redis.Reply) (outcome : Outcome Data.Sequential.Request Data.Response) :
    admissible (Data.Sequential.atomic limits) (Legacy.embedStore initial)
      (embedLegacy history reply) outcome ↔
      ∃ old, Redis.sc initial history old ∧ MatchesReplies reply old.1 ∧
        embedLegacyObservation old = outcome := by
  constructor
  · obtain ⟨log, final⟩ := outcome
    rintro ⟨lifted, ordered, scheduled, observed, legal⟩
    obtain ⟨order, orderSC, rfl⟩ := scOrder_unmap ordered
    have ran := run_iff_legal.mpr legal
    change Data.Sequential.run limits (Legacy.embedStore initial)
      (log.map fun op => (op.id, op.req)) = _ at ran
    rw [scheduled, schedule_map, Data.Sequential.run_legacy] at ran
    change embedLegacyObservation (Redis.run initial order.schedule) = (log, final) at ran
    refine ⟨_, ⟨order, orderSC, rfl⟩, (matches_embed_iff reply _).mp ?_, ran⟩
    rw [ran]
    exact observed
  · rintro ⟨old, ⟨order, ordered, rfl⟩, observed, rfl⟩
    have scheduled : (embedLegacyObservation (Redis.run initial order.schedule)).1.map
        (fun op => (op.id, op.req)) =
          Redis.History.schedule (order.map (Invocation.map embedLegacyCommand)) := by
      rw [occurrences_embed, Redis.run_occurrences, schedule_map]
    refine ⟨_, scOrder_map ordered, scheduled, (matches_embed_iff reply _).mpr observed, ?_⟩
    apply run_iff_legal.mp
    change Data.Sequential.run limits (Legacy.embedStore initial)
      ((embedLegacyObservation (Redis.run initial order.schedule)).1.map (fun op => (op.id, op.req))) =
        embedLegacyObservation (Redis.run initial order.schedule)
    rw [scheduled, schedule_map]
    exact Data.Sequential.run_legacy limits initial order.schedule

end Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory
