module

public import Silmaril.Servers.Redis.BlockingLists.Defs
import Silmaril.Proofs.Servers.Redis.Core

public section

namespace Silmaril.Proofs.Servers.Redis.BlockingLists

open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.BlockingLists
open Data (Limits)

theorem ordinary_projection {s next : Scheduler} {events : List Event}
    (trace : Steps s events next) (noPops : ∀ event ∈ events, event.noPop) :
    let log := events.flatMap Event.dataLog
    Data.Lists.run Limits.default s.store (log.map fun op => (op.id, op.req)) = (log, next.store) := by
  induction trace with
  | nil => rfl
  | @cons s mid next event rest step _ ih =>
    have head := noPops event (by simp)
    have tail := ih (fun e he => noPops e (List.mem_cons_of_mem _ he))
    cases step with
    | push client pushes idle free nonempty =>
      simp only [List.flatMap_cons, Event.dataLog, List.map_append, Scheduler.runPushes, Data.Lists.run] at tail ⊢
      rw [Proofs.Servers.Redis.run_occurrences, Proofs.Servers.Redis.run_append]
      simp only [tail]
    | immediate | wake => exact False.elim head
    | park | dropReady | clock | timeout | cancel => exact tail

theorem pop_legal {s next : Scheduler} {id client : Nat} {request : Pop}
    {trigger : Option Key} {key : Key} {item : Bytes}
    (step : Step s (.popped id client request trigger key item) next) :
    key ∈ request.keys ∧ Data.Lists.atomic Limits.default s.store
      (request.command key) (.ok (.bulk item)) next.store := by
  cases step with
  | immediate _ _ _ _ _ _ _ selected popped => exact ⟨List.mem_of_find?_eq_some selected, popped⟩
  | wake _ _ _ _ _ _ _ _ selected popped => exact ⟨List.mem_of_find?_eq_some selected, popped⟩

theorem during_ready {s next : Scheduler} {event : Event}
    (step : Step s event next) (ready : s.ready ≠ []) :
    (∃ id client request trigger key item, event = .popped id client request (some trigger) key item) ∨
      (∃ key, event = .dropReady key) := by
  cases step with
  | wake => exact Or.inl ⟨_, _, _, _, _, _, rfl⟩
  | dropReady => exact Or.inr ⟨_, rfl⟩
  | push _ _ idle | park _ _ idle | immediate _ _ _ _ _ idle
  | clock _ idle | timeout _ idle | cancel _ _ idle => exact False.elim (ready idle)

private def Issued (s : Scheduler) : Prop :=
  ∀ waiter ∈ s.waiting, waiter.id < s.nextId

private def Available (s : Scheduler) (id : Nat) : Prop :=
  s.nextId ≤ id ∨ ∃ waiter ∈ s.waiting, waiter.id = id

private theorem clientWaiter_mem {s : Scheduler} {client : Nat} {waiter : Waiter}
    (h : s.clientWaiter client = some waiter) : waiter ∈ s.waiting :=
  List.mem_of_find?_eq_some h

private theorem readyWaiter_mem {s : Scheduler} {key : Key} {waiter : Waiter}
    (h : s.readyWaiter key = some waiter) : waiter ∈ s.waiting := by
  unfold Scheduler.readyWaiter at h
  split at h
  · exact List.mem_of_find?_eq_some h
  · contradiction

private theorem due_mem {s : Scheduler} {waiter : Waiter} (h : s.due = [waiter]) :
    waiter ∈ s.waiting :=
  (List.mem_filter.mp (h.symm ▸ List.mem_singleton_self waiter)).1

private theorem issued_remove {s : Scheduler} {id : Nat} (issued : Issued s) :
    ∀ waiter ∈ s.remove id, waiter.id < s.nextId :=
  fun waiter h => issued waiter (List.mem_filter.mp h).1

private theorem issued_step {s next : Scheduler} {event : Event}
    (step : Step s event next) (issued : Issued s) : Issued next := by
  cases step with
  | park =>
    intro waiter h
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact Nat.lt_succ_of_lt (issued waiter h)
    · exact Nat.lt_succ_self _
  | immediate => exact fun waiter h => Nat.lt_succ_of_lt (issued waiter h)
  | wake | timeout => exact issued_remove issued
  | cancel client target =>
    change ∀ waiter ∈ (s.clientWaiter target).elim s.waiting (fun w => s.remove w.id), _
    cases s.clientWaiter target
    · exact issued
    · exact issued_remove issued
  | push | dropReady | clock => exact issued

private theorem available_remove {s : Scheduler} {removed id : Nat}
    (h : s.nextId ≤ id ∨ ∃ waiter ∈ s.remove removed, waiter.id = id) : Available s id := by
  rcases h with h | ⟨waiter, mem, eq⟩
  · exact Or.inl h
  · exact Or.inr ⟨waiter, (List.mem_filter.mp mem).1, eq⟩

private theorem available_step {s next : Scheduler} {event : Event} {id : Nat}
    (step : Step s event next) (h : Available next id) : Available s id := by
  cases step with
  | park client request =>
    rcases h with h | ⟨waiter, mem, eq⟩
    · exact Or.inl (Nat.le_of_succ_le h)
    · simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact Or.inr ⟨waiter, mem, eq⟩
      · exact Or.inl (Nat.le_of_eq eq)
  | immediate =>
    rcases h with h | h
    · exact Or.inl (Nat.le_of_succ_le h)
    · exact Or.inr h
  | wake | timeout => exact available_remove h
  | cancel client target =>
    change s.nextId ≤ id ∨ ∃ w ∈ (s.clientWaiter target).elim s.waiting
      (fun pending => s.remove pending.id), w.id = id at h
    cases found : s.clientWaiter target with
    | none =>
      rw [found] at h
      exact h
    | some =>
      rw [found] at h
      exact available_remove h
  | push | dropReady | clock => exact h

private theorem consumed_remove {s : Scheduler} {waiter : Waiter}
    (issued : Issued s) (mem : waiter ∈ s.waiting) :
    ¬ (s.nextId ≤ waiter.id ∨ ∃ other ∈ s.remove waiter.id, other.id = waiter.id) := by
  rintro (future | ⟨other, kept, eq⟩)
  · exact (Nat.not_le_of_lt (issued waiter mem)) future
  · simpa [Scheduler.remove, eq] using (List.mem_filter.mp kept).2

private theorem completion_consumes {s next : Scheduler} {event : Event} {id : Nat}
    (step : Step s event next) (issued : Issued s) (completes : event.completionId = some id) :
    Available s id ∧ ¬ Available next id := by
  cases step with
  | immediate =>
    obtain rfl : s.nextId = id := Option.some.inj completes
    refine ⟨Or.inl (Nat.le_refl _), ?_⟩
    rintro (future | ⟨waiter, mem, eq⟩)
    · exact Nat.not_succ_le_self _ future
    · exact (Nat.ne_of_lt (issued waiter mem)) eq
  | wake _ _ waiter _ _ _ _ first =>
    obtain rfl : waiter.id = id := Option.some.inj completes
    have mem := readyWaiter_mem first
    exact ⟨Or.inr ⟨waiter, mem, rfl⟩, consumed_remove issued mem⟩
  | timeout waiter _ due =>
    obtain rfl : waiter.id = id := Option.some.inj completes
    have mem := due_mem due
    exact ⟨Or.inr ⟨waiter, mem, rfl⟩, consumed_remove issued mem⟩
  | cancel client target =>
    change (s.clientWaiter target).map Waiter.id = some id at completes
    change Available s id ∧ ¬ (s.nextId ≤ id ∨ ∃ w ∈
      (s.clientWaiter target).elim s.waiting (fun pending => s.remove pending.id), w.id = id)
    cases h : s.clientWaiter target with
    | none => simp [h] at completes
    | some waiter =>
      have eq : waiter.id = id := Option.some.inj (by simpa only [h, Option.map_some] using completes)
      subst id
      have mem := clientWaiter_mem h
      exact ⟨Or.inr ⟨waiter, mem, rfl⟩, consumed_remove issued mem⟩
  | push | park | dropReady | clock => contradiction

private theorem completion_available {s next : Scheduler} {events : List Event} {id : Nat}
    (trace : Steps s events next) (issued : Issued s)
    (mem : id ∈ events.filterMap Event.completionId) : Available s id := by
  induction trace with
  | nil => contradiction
  | @cons s mid next event rest step _ ih =>
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.mp mem
    rcases List.mem_cons.mp he with rfl | he
    · exact (completion_consumes step issued eq).1
    · exact available_step step (ih (issued_step step issued) (List.mem_filterMap.mpr ⟨e, he, eq⟩))

private theorem nodup_from_issued {s next : Scheduler} {events : List Event}
    (trace : Steps s events next) (issued : Issued s) :
    (events.filterMap Event.completionId).Nodup := by
  induction trace with
  | nil => exact List.nodup_nil
  | @cons s mid next event rest step tail ih =>
    have midIssued := issued_step step issued
    rw [List.filterMap_cons]
    cases h : event.completionId with
    | none => exact ih midIssued
    | some id =>
      refine List.nodup_cons.mpr ⟨?_, ih midIssued⟩
      exact fun mem => (completion_consumes step issued h).2 (completion_available tail midIssued mem)

theorem at_most_once {lists : Key → Option (Bytes × List Bytes)} {now : Time} {next : Scheduler} {events : List Event}
    (trace : Steps (.initial lists now) events next) :
    (events.filterMap Event.completionId).Nodup :=
  nodup_from_issued trace (fun _ h => nomatch h)

end Silmaril.Proofs.Servers.Redis.BlockingLists
