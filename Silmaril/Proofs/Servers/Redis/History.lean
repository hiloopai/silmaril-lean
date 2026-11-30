module

public import Silmaril.Servers.Redis.History.Defs
public import Silmaril.Servers.Redis.Thms

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers Silmaril.Servers.Redis
open scoped List

theorem pair_sublist_or_reverse {α : Type} {xs : List α} {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : [a, b] <+ xs ∨ [b, a] <+ xs := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | haTail
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (hne rfl).elim
      · exact .inl (.cons_cons _ (List.singleton_sublist.mpr hb))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (.cons_cons _ (List.singleton_sublist.mpr haTail))
      · exact (ih haTail hb).imp (List.Sublist.cons _) (List.Sublist.cons _)

private theorem order_eq {history order canonical : History}
    (hperm : order.Perm history) (hcanonical : canonical.Perm history)
    {before : Invocation → Invocation → Prop}
    (hasymm : ∀ a ∈ canonical, ∀ b ∈ canonical, before a b → ¬ before b a)
    (hforward : canonical.Pairwise before)
    (hbackward : order.Pairwise (fun a b => ¬ before b a)) :
    order = canonical := by
  have hperm' := hperm.trans hcanonical.symm
  have hbackward' : canonical.Pairwise (fun a b => ¬ before b a) :=
    List.pairwise_iff_forall_sublist.mpr fun hs =>
      hasymm _ (hs.mem (by simp)) _ (hs.mem (by simp)) (hforward.forall_sublist hs)
  refine List.Perm.eq_of_pairwise (le := fun a b => ¬ before b a) ?_ hbackward hbackward' hperm'
  intro a b ha hb hab hba
  by_contra hne
  rcases pair_sublist_or_reverse (hperm'.subset ha) hb hne with h | h
  · exact hba (hforward.forall_sublist h)
  · exact hab (hforward.forall_sublist h)

private theorem precedes_invoked {a b : Invocation} (ha : a.invoked < a.returned)
    (h : a.Precedes b) : a.invoked < b.invoked :=
  h.elim (Nat.lt_trans ha) And.right

theorem concurrent_iff_run_of_order {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (forward : canonical.Pairwise Invocation.Precedes) :
    concurrent store history outcome ↔ run store canonical.schedule = outcome := by
  have asymm : ∀ a ∈ canonical, ∀ b ∈ canonical, a.Precedes b → ¬ b.Precedes a := by
    intro a ha b hb hab hba
    exact Nat.lt_asymm (precedes_invoked (valid.2.2 a (perm.subset ha)) hab)
      (precedes_invoked (valid.2.2 b (perm.subset hb)) hba)
  constructor
  · rintro ⟨order, ⟨_, hp, ho⟩, hr⟩
    rwa [order_eq hp perm asymm forward ho] at hr
  · intro h
    refine ⟨canonical, ⟨valid, perm, List.pairwise_iff_forall_sublist.mpr ?_⟩, h⟩
    intro a b hs
    exact asymm a (hs.mem (by simp)) b (hs.mem (by simp)) (forward.forall_sublist hs)

private theorem oneClientForward {history canonical : History}
    (perm : canonical.Perm history)
    (invocationOrder : canonical.Pairwise (fun a b => a.invoked < b.invoked))
    {client : Nat} (oneClient : ∀ a ∈ history, a.client = client) :
    canonical.Pairwise Invocation.ClientBefore :=
  List.pairwise_iff_forall_sublist.mpr fun hs => ⟨
    (oneClient _ (perm.subset (hs.mem (by simp)))).trans
      (oneClient _ (perm.subset (hs.mem (by simp)))).symm,
    invocationOrder.forall_sublist hs⟩

theorem concurrent_iff_run_of_one_client {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (invocationOrder : canonical.Pairwise (fun a b => a.invoked < b.invoked))
    {client : Nat} (oneClient : ∀ a ∈ history, a.client = client) :
    concurrent store history outcome ↔ run store canonical.schedule = outcome :=
  concurrent_iff_run_of_order valid perm ((oneClientForward perm invocationOrder oneClient).imp Or.inr)

theorem sc_iff_run_of_one_client {store : Store} {history canonical : History}
    {outcome : Observation} (valid : history.Valid) (perm : canonical.Perm history)
    (invocationOrder : canonical.Pairwise (fun a b => a.invoked < b.invoked))
    {client : Nat} (oneClient : ∀ a ∈ history, a.client = client) :
    sc store history outcome ↔ run store canonical.schedule = outcome := by
  have forward := oneClientForward perm invocationOrder oneClient
  constructor
  · rintro ⟨order, ⟨_, hp, ho⟩, hr⟩
    rwa [order_eq hp perm (fun _ _ _ _ hab hba => Nat.lt_asymm hab.2 hba.2)
      forward ho] at hr
  · have backward : canonical.Pairwise (fun a b => ¬ b.ClientBefore a) :=
      List.pairwise_iff_forall_sublist.mpr fun hs hba =>
        Nat.lt_asymm (forward.forall_sublist hs).2 hba.2
    exact fun h => ⟨canonical, ⟨valid, perm, backward⟩, h⟩

private def writeCall : Invocation := ⟨0, 0, .set [] [1], 0, 1⟩
private def readCall : Invocation := ⟨1, 1, .get [], 2, 3⟩
private def staleReply (id : Nat) : Reply := if id = 0 then .ok else .null

theorem sc_without_real_time :
    ∃ history reply, SequentiallyConsistent Store.empty history reply ∧
      ¬ ∃ outcome, concurrent Store.empty history outcome ∧ MatchesReplies reply outcome.1 := by
  let history : History := [writeCall, readCall]
  have hv : history.Valid := by
    simp [history, History.Valid, writeCall, readCall]
  refine ⟨history, staleReply, ?_, ?_⟩
  · let order : History := [readCall, writeCall]
    refine ⟨run Store.empty order.schedule,
      ⟨order, ⟨hv, List.Perm.swap .., ?_⟩, rfl⟩, ?_⟩
    · simp [order, Invocation.ClientBefore, writeCall, readCall]
    · intro op hop
      change op ∈ [⟨1, .get [], .null⟩, ⟨0, .set [] [1], .ok⟩] at hop
      rcases List.mem_cons.mp hop with rfl | hop
      · rfl
      · obtain rfl := List.mem_singleton.mp hop
        rfl
  · rintro ⟨outcome, hrun, hreply⟩
    have hfixed := (concurrent_iff_run_of_order hv (List.Perm.refl history)
      (by simp [history, Invocation.Precedes, writeCall, readCall])).mp hrun
    subst outcome
    have h := hreply ⟨1, .get [], .bulk [1]⟩ (by
      change (⟨1, .get [], .bulk [1]⟩ : State.Op Command Reply) ∈
        [⟨0, .set [] [1], .ok⟩, ⟨1, .get [], .bulk [1]⟩]
      simp)
    cases h

end Silmaril.Proofs.Servers.Redis
