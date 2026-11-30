module

public import Silmaril.Servers.Redis.Trace.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Trace

open Silmaril.Servers.Redis Silmaril.Servers

private theorem perm_of_split {Call : Type} {remaining before after : List Call}
    {index : Nat} {first : Call}
    (found : List.splitAt index remaining = (before, first :: after)) :
    (first :: (before ++ after)).Perm remaining := by
  rw [List.splitAt_eq] at found
  have joined := congrArg (fun parts : List Call × List Call => parts.1 ++ parts.2) found
  change remaining.take index ++ remaining.drop index = before ++ first :: after at joined
  rw [List.take_append_drop] at joined
  rw [joined]
  exact List.perm_middle.symm

theorem scheduleBy_sound {Call : Type} {precedes : Call → Call → Prop} [DecidableRel precedes]
    {remaining order : List Call} {choices : List Nat}
    (accepted : Redis.Trace.scheduleBy? precedes remaining choices = some order) :
    order.Perm remaining ∧ order.Pairwise (fun first second => ¬ precedes second first) ∧
      choices.length = order.length := by
  induction choices generalizing remaining order with
  | nil =>
    cases remaining with
    | nil =>
      change some [] = some order at accepted
      cases accepted
      exact ⟨.rfl, .nil, rfl⟩
    | cons _ _ =>
      change none = some order at accepted
      cases accepted
  | cons index choices ih =>
    cases found : List.splitAt index remaining with
    | mk before suffix =>
      cases suffix with
      | nil =>
        simp only [Redis.Trace.scheduleBy?, found] at accepted
        cases accepted
      | cons first after =>
        simp only [Redis.Trace.scheduleBy?, found] at accepted
        split at accepted
        next enabled =>
          obtain ⟨tail, decoded, rfl⟩ := Option.map_eq_some_iff.mp accepted
          obtain ⟨perm, ordered, count⟩ := ih decoded
          exact ⟨(perm.cons first).trans (perm_of_split found),
            ordered.cons (fun later member => enabled later (perm.mem_iff.mp member)),
            congrArg (· + 1) count⟩
        next _ => cases accepted

theorem scheduleBy_complete {Call : Type} (precedes : Call → Call → Prop) [DecidableRel precedes]
    {remaining order : List Call} (perm : order.Perm remaining)
    (ordered : order.Pairwise (fun first second => ¬ precedes second first)) :
    ∃ choices, Redis.Trace.scheduleBy? precedes remaining choices = some order := by
  induction order generalizing remaining with
  | nil =>
    have empty := perm.symm.eq_nil
    subst remaining
    exact ⟨[], rfl⟩
  | cons first tail ih =>
    have member : first ∈ remaining := perm.mem_iff.mp (by simp)
    obtain ⟨before, after, rfl⟩ := List.append_of_mem member
    have tailPerm : tail.Perm (before ++ after) := (perm.trans List.perm_middle).cons_inv
    obtain ⟨respectsHead, respectsTail⟩ := List.pairwise_cons.mp ordered
    have enabled : ∀ later ∈ before ++ after, ¬ precedes later first :=
      fun later member => respectsHead later (tailPerm.mem_iff.mpr member)
    obtain ⟨choices, accepted⟩ := ih tailPerm respectsTail
    refine ⟨before.length :: choices, ?_⟩
    simp only [Redis.Trace.scheduleBy?, List.splitAt_eq, List.take_left, List.drop_left,
      ite_eq_left enabled, accepted, Option.map_some]

theorem scSchedule_sound {Req : Type} {history order : History Req} {choices : List Nat}
    (accepted : Redis.Trace.scSchedule? history choices = some order) :
    SCOrder history order ∧ choices.length = history.length := by
  unfold Redis.Trace.scSchedule? at accepted
  split at accepted
  next valid =>
    obtain ⟨perm, ordered, count⟩ := scheduleBy_sound accepted
    exact ⟨⟨valid, perm, ordered⟩, count.trans perm.length_eq⟩
  next _ => cases accepted

theorem scSchedule_complete {Req : Type} {history order : History Req}
    (ordered : SCOrder history order) :
    ∃ choices, Redis.Trace.scSchedule? history choices = some order := by
  unfold Redis.Trace.scSchedule?
  simp only [ite_eq_left ordered.1]
  exact scheduleBy_complete Invocation.ClientBefore ordered.2.1 ordered.2.2

theorem run_sound {store : Store} {history : History} {choices : List Nat} {outcome : Observation}
    (accepted : Redis.Trace.run store history choices = some outcome) :
    concurrent store history outcome ∧ choices.length = history.length := by
  unfold Redis.Trace.run at accepted
  split at accepted
  next valid =>
    obtain ⟨order, decoded, observed⟩ := Option.map_eq_some_iff.mp accepted
    unfold Redis.Trace.schedule? at decoded
    obtain ⟨perm, ordered, count⟩ := scheduleBy_sound decoded
    exact ⟨⟨order, ⟨valid, perm, ordered⟩, observed⟩, count.trans perm.length_eq⟩
  next _ => cases accepted

theorem run_complete {store : Store} {history : History} {outcome : Observation}
    (observed : concurrent store history outcome) :
    ∃ choices, Redis.Trace.run store history choices = some outcome := by
  obtain ⟨order, ⟨valid, perm, ordered⟩, result⟩ := observed
  have existsChoices : ∃ choices, Redis.Trace.schedule? history choices = some order := by
    unfold Redis.Trace.schedule?
    exact scheduleBy_complete Invocation.Precedes perm ordered
  obtain ⟨choices, decoded⟩ := existsChoices
  exact ⟨choices, by simp [Redis.Trace.run, valid, decoded, result]⟩

end Silmaril.Proofs.Servers.Redis.Trace
