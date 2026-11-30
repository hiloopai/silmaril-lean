module

public import Silmaril.Servers.Redis.Data.AdmissibleHistory.Defs
public import Silmaril.Servers.Redis.Trace.Thms
public import Silmaril.Servers.Core.Thms
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory

open Silmaril.Servers Silmaril.Servers.Redis Silmaril.Servers.Redis.Data.AdmissibleHistory

variable {Req Resp : Type}

/-- The State log and the core machine record the same steps and ending state. -/
private theorem legal_iff_run {handler : State.Atomic Data.Store Req Resp}
    {initial final : Data.Store} {log : List (State.Op Req Resp)} :
    State.Legal handler initial log final ↔
      handler.machine.Run initial (State.opsHistory log) final := by
  induction log generalizing initial with
  | nil =>
    exact ⟨fun h => h ▸ .nil _, fun h => by cases h; rfl⟩
  | cons op rest ih =>
    constructor
    · rintro ⟨next, hstep, hrest⟩
      exact .cons hstep (ih.mp hrest)
    · intro h
      cases h with
      | cons hstep hrest => exact ⟨_, hstep, ih.mpr hrest⟩

private theorem serialLog_eq_iff {reply : Nat → Resp} {order : Redis.History Req}
    {log : List (State.Op Req Resp)} :
    serialLog reply order = log ↔
      log.map (fun op => (op.id, op.req)) = order.schedule ∧ MatchesReplies reply log := by
  constructor
  · rintro rfl
    exact ⟨by simp [serialLog, Redis.History.schedule, List.map_map], by simp [MatchesReplies, serialLog]⟩
  · rintro ⟨schedule, observed⟩
    induction order generalizing log with
    | nil => simpa [serialLog, Redis.History.schedule] using schedule.symm
    | cons call tail ih =>
      cases log with
      | nil => simp [Redis.History.schedule] at schedule
      | cons op rest =>
        obtain ⟨⟨idEq, reqEq⟩, tailEq⟩ := List.cons.inj (by
          simpa only [List.map_cons, Redis.History.schedule] using schedule)
          |>.imp Prod.mk.inj id
        have replyEq := observed op (List.mem_cons_self ..)
        have restEq := ih tailEq (fun o ho => observed o (List.mem_cons_of_mem _ ho))
        cases op
        simp_all [serialLog]

theorem replay_sound {handler : State.Atomic Data.Store Req Resp}
    {initial final : Data.Store} {history : Completed Req Resp} {choices : List Nat}
    {log : List (State.Op Req Resp)} (h : replay handler initial (history, choices) (log, final)) :
    admissible handler initial history (log, final) := by
  obtain ⟨order, decoded, logEq, run⟩ := h
  obtain ⟨schedule, observed⟩ := serialLog_eq_iff.mp logEq
  exact ⟨order, (Redis.Trace.scSchedule_sound decoded).1, schedule, observed, legal_iff_run.mpr run⟩

theorem replay_complete {handler : State.Atomic Data.Store Req Resp}
    {initial final : Data.Store} {history : Completed Req Resp}
    {log : List (State.Op Req Resp)} (h : admissible handler initial history (log, final)) :
    ∃ choices, replay handler initial (history, choices) (log, final) := by
  obtain ⟨order, ordered, schedule, observed, legal⟩ := h
  obtain ⟨choices, decoded⟩ := Redis.Trace.scSchedule_complete ordered
  exact ⟨choices, order, decoded, serialLog_eq_iff.mpr ⟨schedule, observed⟩, legal_iff_run.mp legal⟩

theorem project_iff {handler : State.Atomic Data.Store Req Resp} {initial final : Data.Store}
    {history : Completed Req Resp} {trace : Servers.Trace (State.sig Req Resp)} :
    (∃ choices, project handler initial (history, choices) (trace, final)) ↔
      ∃ log, admissible handler initial history (log, final) ∧ serialTrace log = trace := by
  constructor
  · rintro ⟨choices, ⟨log, ending⟩, replayed, projected⟩
    obtain ⟨traceEq, rfl⟩ := Prod.mk.inj projected
    exact ⟨log, replay_sound replayed, traceEq⟩
  · rintro ⟨log, admitted, rfl⟩
    obtain ⟨choices, replayed⟩ := replay_complete admitted
    exact ⟨choices, (log, final), replayed, rfl⟩

theorem serialTrace_legal {handler : State.Atomic Data.Store Req Resp}
    {initial final : Data.Store} {history : Completed Req Resp}
    {log : List (State.Op Req Resp)} (h : admissible handler initial history (log, final)) :
    Sen.lin (fun ops => handler.machine.Run initial ops final) (serialTrace log) := by
  obtain ⟨order, ⟨valid, perm, _⟩, schedule, _, legal⟩ := h
  have ids := congrArg (List.map Prod.fst) schedule
  simp only [List.map_map, Function.comp_def, Redis.History.schedule] at ids
  have unique : (log.map State.Op.id).Nodup := by
    rw [ids]
    exact (perm.map Invocation.id).nodup_iff.mpr valid.1
  have injective : Function.Injective (fun i : Nat => (⟨i, 0⟩ : ReqId)) :=
    fun _ _ eq => congrArg ReqId.conn eq
  apply (Sen.lin_seq_iff _ ?_).mpr
  · simpa only [List.map_map, Function.comp_def, State.opsHistory] using legal_iff_run.mp legal
  · simpa only [List.map_map, Function.comp_def] using unique.map injective

end Silmaril.Proofs.Servers.Redis.Data.AdmissibleHistory
