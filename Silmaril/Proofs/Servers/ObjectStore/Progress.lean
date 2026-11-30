module

public import Silmaril.Servers.ObjectStore.Progress.Defs

namespace Silmaril.Proofs.Servers.ObjectStore

open Silmaril.Servers.State Silmaril.Servers.ObjectStore

variable {Value : Type} {others : Nat}

private theorem preserves_without_mutation
    {c d : Conf (replicated Value others).σ (Request Value) (Response Value)}
    (h : Step (replicated Value others).handler (replicated Value others).env c d)
    (noMutation : ∀ op, d.log = c.log ++ [op] → op.req = .get) (r : Replica others) :
    d.st.latest = c.st.latest ∧ (c.st.copies r = c.st.latest → d.st.copies r = d.st.latest) := by
  cases h with
  | arrive | respond => exact ⟨rfl, id⟩
  | @run i req resp next _ _ executes =>
    have get : req = .get := noMutation ⟨i, req, resp⟩ rfl
    obtain ⟨serving, executes⟩ := executes
    subst req
    have eq : c.st = next := congrArg Prod.snd executes
    subst next
    exact ⟨rfl, id⟩
  | env refresh =>
    obtain ⟨serving, rfl⟩ := refresh
    exact ⟨rfl, fun current => by simp [ReplicaState.refresh, current]⟩

private theorem persists (p : Nat → Prop) {start : Nat} (initial : p start)
    (step : ∀ n, start ≤ n → p n → p (n + 1)) : ∀ n, start ≤ n → p n := by
  intro n h
  induction h with
  | refl => exact initial
  | step hn ih => exact step _ hn ih

private theorem common_bound {count : Nat} (p : Fin count → Nat → Prop)
    (existsTime : ∀ r, ∃ n, p r n) : ∃ bound, ∀ r, ∃ n, n ≤ bound ∧ p r n := by
  induction count with
  | zero => exact ⟨0, fun r => r.elim0⟩
  | succ count ih =>
    obtain ⟨first, hfirst⟩ := existsTime 0
    obtain ⟨rest, hrest⟩ := ih (fun r => p r.succ) (fun r => existsTime r.succ)
    refine ⟨max first rest, Fin.cases ⟨first, Nat.le_max_left .., hfirst⟩ ?_⟩
    intro r
    obtain ⟨n, hn, hr⟩ := hrest r
    exact ⟨n, Nat.le_trans hn (Nat.le_max_right ..), hr⟩

public theorem converges (run : ReplicaRun Value others) (cutoff : Nat)
    (quiet : run.QuiescentFrom cutoff) (delivery : run.RefreshesAfter cutoff) :
    run.ConvergesAfter cutoff := by
  have advances := fun n hn r => preserves_without_mutation (run.step n) (quiet n hn) r
  have authority := persists (fun n => (run.conf n).st.latest = (run.conf cutoff).st.latest)
    rfl (fun n hn prev => (advances n hn 0).1.trans prev)
  obtain ⟨bound, delivered⟩ := common_bound _ delivery
  refine ⟨max cutoff (bound + 1), Nat.le_max_left .., ?_⟩
  intro n settled r
  obtain ⟨t, ht, cutoff_le, refresh⟩ := delivered r
  have current : (run.conf (t + 1)).st.copies r = (run.conf (t + 1)).st.latest := by
    rw [refresh]
    simp [ReplicaState.refresh]
  have stays := persists (fun time => (run.conf time).st.copies r = (run.conf time).st.latest)
    current (fun time htime => (advances time (by omega) r).2)
  exact (stays n (by omega)).trans (authority n (by omega))

/-- Refresh one replica per step in cyclic order. Calls and replies stay fixed. -/
private def refreshSequence
    (c : Conf (ReplicaState Value others) (Request Value) (Response Value)) :
    Nat → Conf (ReplicaState Value others) (Request Value) (Response Value)
  | 0 => c
  | n + 1 =>
    let prev := refreshSequence c n
    { prev with st := prev.st.refresh (Fin.ofNat (others + 1) n) }

public theorem convergent_continuation {history : History Value}
    (admitted : (replicated Value others).Hists history) :
    ∃ run : ReplicaRun Value others, (replicated Value others).Reach (run.conf 0) ∧
      (∀ n, (run.conf n).hist = history) ∧ run.QuiescentFrom 0 ∧
      run.RefreshesAfter 0 ∧ run.ConvergesAfter 0 := by
  obtain ⟨c, reachable, observed⟩ := admitted
  let run : ReplicaRun Value others :=
    ⟨refreshSequence c, fun n => .env ⟨Fin.ofNat (others + 1) n, rfl⟩⟩
  have sameHistory (n : Nat) : (run.conf n).hist = history := by
    induction n with
    | zero => exact observed
    | succ _ ih => exact ih
  have quiet : run.QuiescentFrom 0 := by
    intro n _ op added
    have eq : (run.conf n).log = (run.conf n).log ++ [op] := added
    have lengths := congrArg List.length eq
    simp at lengths
  have delivery : run.RefreshesAfter 0 := by
    intro r
    refine ⟨r.val, Nat.zero_le _, ?_⟩
    change { run.conf r.val with st := (run.conf r.val).st.refresh (Fin.ofNat (others + 1) r.val) }
      = _
    rw [Fin.ofNat_val_eq_self]
  exact ⟨run, reachable, sameHistory, quiet, delivery, converges run 0 quiet delivery⟩

end Silmaril.Proofs.Servers.ObjectStore
