module

public import Silmaril.Servers.Redis.Institution.Defs
public import Silmaril.Servers.Redis.Thms
public import Silmaril.Servers.Redis.History.Thms
public import Silmaril.Servers.State.Traces.Thms
import Silmaril.Proofs.Servers.Redis.History
import Mathlib.Data.List.Nodup

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers Silmaril.Servers.Redis
open scoped List

theorem machine_run_iff (initial : Store) (log : List (State.Op Command Reply)) (final : Store) :
    machine.Run initial (State.opsHistory log) final ↔
      run initial (log.map fun o => (o.id, o.req)) = (log, final) := by
  induction log generalizing initial with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · intro h
      have he := congrArg Prod.snd h
      change initial = final at he
      subst final
      exact .nil _
  | cons op rest ih =>
    constructor
    · intro h
      cases h with
      | cons hstep hrest =>
        have hrest' := (ih _).mp hrest
        change step initial op.req = (_, _) at hstep
        cases op
        simp only [List.map_cons, runSchedule, hstep, hrest']
    · intro h
      cases hs : step initial op.req with
      | mk resp next =>
        simp only [List.map_cons, runSchedule, hs, Prod.mk.injEq, List.cons.injEq] at h
        have he : resp = op.resp := congrArg State.Op.resp h.1.1
        refine .cons ?_ ((ih next).mpr (Prod.ext h.1.2 h.2))
        change step initial op.req = (op.resp, next)
        simpa only [he] using hs

theorem model_logTrace_iff (initial : Store) (log : List (State.Op Command Reply))
    (unique : (log.map State.Op.id).Nodup) :
    (model initial).Tr (logTrace log) ↔
      ∃ final, run initial (log.map fun o => (o.id, o.req)) = (log, final) := by
  have hunique : ((log.map fun op => (⟨op.id, 0⟩, op.req, op.resp) :
      List (ReqId × Command × Reply)).map Prod.fst).Nodup := by
    have hinj : Function.Injective (fun id => (⟨id, 0⟩ : ReqId)) :=
      fun _ _ h => congrArg ReqId.conn h
    simpa only [List.map_map, Function.comp_def] using unique.map hinj
  rw [model, State.closed_model_tr_iff, Machine.server_tr_iff, logTrace, Sen.lin_seq_iff _ hunique,
    List.map_map]
  have hconn : State.OnePerConn (logTrace log) := by
    intro event h
    simp only [logTrace, Trace.seq, List.flatMap_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at h
    obtain ⟨op, _, rfl | rfl⟩ := h <;> rfl
  change (∃ final, machine.Run initial (State.opsHistory log) final) ∧
    State.OnePerConn (logTrace log) ↔ _
  exact ⟨fun ⟨⟨final, h⟩, _⟩ => ⟨final, (machine_run_iff initial log final).mp h⟩,
    fun ⟨final, h⟩ => ⟨⟨final, (machine_run_iff initial log final).mpr h⟩, hconn⟩⟩

private theorem call_mem_timeline {history : History} {reply : Nat → Reply} {time id : Nat}
    {cmd : Command} :
    (time, State.Ev.call id cmd) ∈ history.timeline reply ↔
      ∃ a ∈ history, a.invoked = time ∧ a.id = id ∧ a.command = cmd := by
  simp [History.timeline, eq_comm]

private theorem ret_mem_timeline {history : History} {reply : Nat → Reply} {time id : Nat}
    {response : Reply} :
    (time, State.Ev.ret id response) ∈ history.timeline reply ↔
      ∃ a ∈ history, a.returned = time ∧ a.id = id ∧ reply id = response := by
  constructor
  · intro h
    obtain ⟨a, ha, hm⟩ := List.mem_flatMap.mp (List.mem_mergeSort.mp h)
    rcases List.mem_cons.mp hm with he | he
    · cases congrArg Prod.snd he
    · have he := List.mem_singleton.mp he
      have ht := congrArg Prod.fst he
      have he' : State.Ev.ret id response = State.Ev.ret a.id (reply a.id) := congrArg Prod.snd he
      injection he' with hi hs
      exact ⟨a, ha, ht.symm, hi.symm, by rw [hi, hs]⟩
  · rintro ⟨a, ha, rfl, rfl, rfl⟩
    exact List.mem_mergeSort.mpr (List.mem_flatMap.mpr
      ⟨a, ha, List.mem_cons_of_mem _ (by simp)⟩)

private theorem timeline_sorted (history : History) (reply : Nat → Reply) :
    (history.timeline reply).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold History.timeline
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun (a b : Nat × State.Ev Command Reply) => decide (a.1 ≤ b.1))
      (by intro a b c; simpa only [decide_eq_true_eq] using @Nat.le_trans a.1 b.1 c.1)
      (by intro a b; simp [Nat.le_total]) _)

theorem retBeforeCall_iff {history : History} {reply : Nat → Reply}
    (valid : history.Valid) {first second : Nat} :
    State.RetBeforeCall (history.toStateHist reply) first second ↔
      ∃ a ∈ history, ∃ b ∈ history, a.id = first ∧ b.id = second ∧ a.returned < b.invoked := by
  have uniqueTimes : ((history.timeline reply).map Prod.fst).Nodup := by
    unfold History.timeline
    apply (List.mergeSort_perm _ _ |>.map Prod.fst).nodup_iff.mpr
    simpa only [List.map_flatMap, List.map_cons, List.map_nil] using valid.2.1
  constructor
  · rintro ⟨response, cmd, h⟩
    obtain ⟨events, hsub, hm⟩ := List.sublist_map_iff.mp h
    obtain ⟨⟨t, er⟩, rest, rfl, rfl, htail⟩ := List.map_eq_cons_iff.mp hm.symm
    obtain ⟨⟨u, ec⟩, tail, rfl, rfl, hnil⟩ := List.map_eq_cons_iff.mp htail
    obtain rfl := List.map_eq_nil_iff.mp hnil
    have hr := hsub.mem (List.mem_cons_self (a := (t, State.Ev.ret first response)))
    have hc := hsub.mem (List.mem_cons_of_mem (t, State.Ev.ret first response)
      (List.mem_cons_self (a := (u, State.Ev.call second cmd))))
    obtain ⟨a, ha, rfl, hi, _⟩ := ret_mem_timeline.mp hr
    obtain ⟨b, hb, rfl, hj, _⟩ := call_mem_timeline.mp hc
    have hne : a.returned ≠ b.invoked := by
      intro he
      have endpoints := List.inj_on_of_nodup_map uniqueTimes hr hc he
      cases congrArg Prod.snd endpoints
    exact ⟨a, ha, b, hb, hi, hj, Nat.lt_of_le_of_ne
      ((timeline_sorted history reply).forall_sublist hsub) hne⟩
  · rintro ⟨a, ha, b, hb, rfl, rfl, ht⟩
    have hr : (a.returned, State.Ev.ret a.id (reply a.id)) ∈ history.timeline reply :=
      ret_mem_timeline.mpr ⟨a, ha, rfl, rfl, rfl⟩
    have hc : (b.invoked, State.Ev.call b.id b.command) ∈ history.timeline reply :=
      call_mem_timeline.mpr ⟨b, hb, rfl, rfl, rfl⟩
    rcases pair_sublist_or_reverse hr hc (fun he => (Nat.ne_of_lt ht) (congrArg Prod.fst he)) with h | h
    · exact ⟨reply a.id, b.command, h.map Prod.snd⟩
    · exact (Nat.not_le_of_gt ht ((timeline_sorted history reply).forall_sublist h)).elim

private theorem state_explanation {initial : Store} {history order : History}
    {reply : Nat → Reply} (valid : history.Valid) (perm : order.Perm history)
    (observed : MatchesReplies reply (run initial order.schedule).1) :
    let log := (run initial order.schedule).1
    State.Explains atomic initial (history.toStateHist reply) log ∧
      (order.Pairwise (fun a b => ¬ b.returned < a.invoked) →
        State.RealTime (history.toStateHist reply) log) := by
  let log := (run initial order.schedule).1
  have hocc : log.map (fun op => (op.id, op.req)) = order.schedule := run_occurrences initial _
  have hids : log.map State.Op.id = order.map Invocation.id := by
    simpa only [History.schedule, List.map_map, Function.comp_def] using
      congrArg (List.map Prod.fst) hocc
  have callIn : ∀ a ∈ history, State.Ev.call a.id a.command ∈ history.toStateHist reply :=
    fun a ha => List.mem_map_of_mem (call_mem_timeline.mpr ⟨a, ha, rfl, rfl, rfl⟩)
  have logId : ∀ a ∈ history, ∃ o ∈ log, o.id = a.id := by
    intro a ha
    apply List.mem_map.mp
    rw [hids]
    exact List.mem_map_of_mem (perm.mem_iff.mpr ha)
  refine ⟨⟨⟨_, run_legal initial _⟩, by rw [hids]; exact (perm.map _).nodup_iff.mpr valid.1,
    ?_, ?_⟩, ?_⟩
  · intro op hop
    have hm := List.mem_map_of_mem (f := fun o : State.Op Command Reply => (o.id, o.req)) hop
    rw [hocc] at hm
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
    have hc := callIn a (perm.subset ha)
    have hi : a.id = op.id := congrArg Prod.fst he
    have hcmd : a.command = op.req := congrArg Prod.snd he
    rwa [hi, hcmd] at hc
  · intro id response hr
    obtain ⟨⟨time, _⟩, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨a, ha, _, rfl, he⟩ := ret_mem_timeline.mp ht
    obtain ⟨o, ho, hi⟩ := logId a ha
    exact ⟨o, ho, hi, (observed o ho).trans (hi ▸ he)⟩
  · intro ordered idA idB hr y hy hidB
    obtain ⟨a, ha, b, hb, rfl, rfl, hrt⟩ := (retBeforeCall_iff valid).mp hr
    obtain ⟨x, hx, hidx⟩ := logId a ha
    have hne : x ≠ y := by
      intro he
      have hab := List.inj_on_of_nodup_map valid.1 ha hb (hidx.symm.trans (he ▸ hidB))
      subst b
      exact Nat.lt_asymm hrt (valid.2.2 a ha)
    rcases pair_sublist_or_reverse hx hy hne with hf | hr
    · exact ⟨x, y, hidx, hidB, hf⟩
    · have reverse := hr.map State.Op.id
      simp only [List.map_cons, List.map_nil, hidx, hidB, hids] at reverse
      obtain ⟨requests, hs, hm⟩ := List.sublist_map_iff.mp reverse
      obtain ⟨b', rest, rfl, hb', htail⟩ := List.map_eq_cons_iff.mp hm.symm
      obtain ⟨a', tail, rfl, ha', hnil⟩ := List.map_eq_cons_iff.mp htail
      obtain rfl := List.map_eq_nil_iff.mp hnil
      have heA := List.inj_on_of_nodup_map valid.1 (perm.subset (hs.mem (by simp))) ha ha'
      have heB := List.inj_on_of_nodup_map valid.1 (perm.subset (hs.mem (by simp))) hb hb'
      subst a'
      subst b'
      exact (ordered.forall_sublist hs hrt).elim

theorem concurrent_state_linearizable {initial : Store} {history : History}
    {outcome : Observation} {reply : Nat → Reply}
    (h : concurrent initial history outcome) (observed : MatchesReplies reply outcome.1) :
    State.Linearizable atomic initial (history.toStateHist reply) := by
  obtain ⟨order, ⟨valid, perm, ordered⟩, rfl⟩ := h
  obtain ⟨explains, realTime⟩ := state_explanation valid perm observed
  exact ⟨_, explains, realTime (ordered.imp fun h hrt => h (.inl hrt))⟩

theorem sc_state_serializable {initial : Store} {history : History}
    {reply : Nat → Reply} (h : SequentiallyConsistent initial history reply) :
    State.Serializable atomic initial (history.toStateHist reply) := by
  obtain ⟨_, ⟨order, ⟨valid, perm, _⟩, rfl⟩, observed⟩ := h
  exact ⟨_, (state_explanation valid perm observed).1⟩

private def pipelinedSet : Invocation := ⟨0, 0, .set [] [1], 0, 2⟩
private def pipelinedGet : Invocation := ⟨1, 0, .get [], 1, 3⟩
private def pipelinedReply (id : Nat) : Reply := if id = 0 then .ok else .null

theorem state_linearizable_without_client_order :
    ∃ history reply, State.Linearizable atomic Store.empty (history.toStateHist reply) ∧
      ¬ SequentiallyConsistent Store.empty history reply := by
  let history : History := [pipelinedSet, pipelinedGet]
  let order : History := [pipelinedGet, pipelinedSet]
  have valid : history.Valid := by simp [history, History.Valid, pipelinedSet, pipelinedGet]
  have observed : MatchesReplies pipelinedReply (run Store.empty order.schedule).1 := by
    intro op hop
    change op ∈ [⟨1, .get [], .null⟩, ⟨0, .set [] [1], .ok⟩] at hop
    rcases List.mem_cons.mp hop with rfl | hop
    · rfl
    · obtain rfl := List.mem_singleton.mp hop
      rfl
  refine ⟨history, pipelinedReply, ?_, ?_⟩
  · obtain ⟨explains, realTime⟩ := state_explanation valid (List.Perm.swap _ _ []) observed
    exact ⟨_, explains, realTime (by simp [pipelinedSet, pipelinedGet])⟩
  · rintro ⟨outcome, hsc, hreply⟩
    have hfixed := (Redis.sc_iff_run_of_one_client valid (List.Perm.refl history)
      (by simp [history, pipelinedSet, pipelinedGet])
      (client := 0) (by simp [history, pipelinedSet, pipelinedGet])).mp hsc
    subst outcome
    have h := hreply ⟨1, .get [], .bulk [1]⟩ (by
      change (⟨1, .get [], .bulk [1]⟩ : State.Op Command Reply) ∈
        [⟨0, .set [] [1], .ok⟩, ⟨1, .get [], .bulk [1]⟩]
      simp)
    cases h

end Silmaril.Proofs.Servers.Redis
