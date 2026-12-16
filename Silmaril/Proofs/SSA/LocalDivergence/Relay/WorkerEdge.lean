module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms

/-! Worker step inversion in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs.WorkerEdge

open Pool
variable {X : Type} {w : Worker} {s t : ℤ} {i : ℕ} {k k' : Phase}
  {σ σ' : Config X} {g p z : PartR} {B N : Finset ℤ}

theorem of_step (hF : FitsAt sem σ g z) (ht : σ.pool.val s = some (work w k, p))
    (ho : Owned w i k p) (hs : Step engine sem σ g s B N σ') :
    ∃ k', WEdge w s k σ B N k' σ' ∧
      ∃ p', σ'.pool.val s = some (work w k', p') ∧ Owned w i k' p' := by
  have hroot := ht
  cases k with
  | take a =>
    rw [work_take] at hroot
    obtain ⟨_, p', _, rfl, rfl, ha, rfl⟩ := hs.acquire_inv hroot
    exact ⟨_, .take ht ha, p', FMap.val_insert_self .., (ho.take_act hF.good ha).2.2.2⟩
  | look a =>
    rw [work_look] at hroot
    obtain ⟨m, hm, _, ho'⟩ := ho.look_read
    obtain ⟨rfl, _, rfl⟩ := Relay.read_inv hs hroot hm
    exact ⟨_, .look ht hm, p, FMap.val_insert_self .., ho'⟩
  | make x n a =>
    rw [work_make] at hroot
    obtain ⟨_, _, p', _, rfl, rfl, ha, rfl⟩ := hs.newlock_inv hroot
    exact ⟨_, .make ht ha, p', FMap.val_insert_self .., (ho.make_act ha).2⟩
  | collect x n a ℓ =>
    rw [work_collect] at hroot
    obtain ⟨_, p', _, rfl, rfl, ha, rfl⟩ := hs.acquire_inv hroot
    exact ⟨_, .collect ht ha, p', FMap.val_insert_self .., (ho.collect_act hF.good ha).2.2.2⟩
  | write m a =>
    rw [work_write] at hroot
    obtain ⟨hw, ho'⟩ := ho.write_update
    obtain ⟨⟨old⟩, hm⟩ := Option.ne_none_iff_exists'.mp hw
    obtain ⟨rfl, _, rfl⟩ := Relay.write_inv hs hroot hw
    exact ⟨_, .write ht hm, _, FMap.val_insert_self .., ho'⟩
  | give m a =>
    rw [work_give] at hroot
    obtain ⟨_, p', _, rfl, rfl, ha, rfl⟩ := hs.release_inv hroot
    exact ⟨_, .give ht ha, p', FMap.val_insert_self .., (ho.give_act ha).2.2.2⟩
  | blocked =>
    rw [work_blocked] at hroot
    exact (Relay.blocked_inv hs hroot).elim

theorem pool_dom (h : WEdge w s k σ B N k' σ') : σ'.pool.dom = σ.pool.dom := by
  cases h <;>
    simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert] <;>
    exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ‹σ.pool.val s = some _›)

end SSA.LocalDivergence.Relay.Proofs.WorkerEdge
