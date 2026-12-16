module

public import Silmaril.SSA.LocalDivergence.Relay.Custody.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms

/-! Full-cell exclusion in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Custody
open Pool SepAlg
open scoped ProdAlg

variable {X : Type} {σ : Config X} {g p r z : PartR} {s y ℓ : ℤ} {c : Credit} {v : Code X}
  {e : Slot ℤ} {f : Formula}

private theorem part_absent (h : e ∉ σ.slots) : σ.part g e = emp := by
  cases e <;> simp [FMap.not_mem_dom_iff] at h <;> simp [Cfg.part, Cfg.tokPart, optTok, h]

/-- A whole unheld cell forces a free lock with a deposit satisfying its formula. -/
private theorem free_of_full (hf : FitsAt sem σ g z) (hp : Sub (cell World y (LCell.full false f)) z) :
    ∃ q ∈ sem f, σ.lk.val y = some (f, .free q) := by
  obtain ⟨⟨f', d⟩, hd, he⟩ :=
    Option.map_eq_some_iff.mp ((hf.agree.cells y).symm.trans (cell_full_sub hp))
  have hform : f' = f := congrArg LCell.fml he
  subst f'
  have hh : d.isHeld = false := congrArg LCell.held he
  cases d with
  | held => cases hh
  | free q => exact ⟨q, hf.good.free _ _ _ hd, hd⟩

private theorem seal_free (hf : FitsAt sem σ g z) (hp : Sub (sealPart y c 0) z) :
    σ.lk.val y = some (.credential c, .free emp) := by
  rw [sealPart, fraction_zero] at hp
  obtain ⟨q, hq, hl⟩ := free_of_full hf hp
  exact (Set.mem_singleton_iff.mp hq) ▸ hl

/-- When one factor has a whole cell, no slot in the other factor can have a share. -/
private theorem excludes {S : Finset (Slot ℤ)} {b : Bool} (hp : Sub (cell World y (LCell.full b f)) p)
    (hr : BigJoin (σ.part g) S r) (hj : Join p r z) (he : e ∈ σ.slots → e ∈ S) :
    (σ.part g e).2.2.1.val y = none := by
  by_cases hm : e ∈ σ.slots
  · obtain ⟨_, _, hj'⟩ := hr.take (he hm)
    obtain ⟨_, h, _⟩ := join_assoc' hj hj'
    cases hv : (σ.part g e).2.2.1.val y with
    | none => rfl
    | some _ =>
      obtain ⟨_, hc, _⟩ := FMap.join_val_some (join_comm h.2.2.1) hv (cell_full_sub hp)
      exact (LCell.not_cjoin_full hc).elim
  · rw [part_absent hm]
    rfl

theorem full_excludes {b : Bool} (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p))
    (hp : Sub (cell World y (LCell.full b f)) p) (hne : e ≠ .thr s) :
    (σ.part g e).2.2.1.val y = none := by
  obtain ⟨_, hr, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  exact excludes hp hr hj fun hm => Finset.mem_erase.mpr ⟨hne, hm⟩

theorem full {k : Phase} (hk : ∀ a n task ℓ, k ≠ .collect a n task ℓ)
    (hp : Sub (sealPart y c 0) p) (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p)) :
    Custody σ g s y c k := by
  obtain ⟨_, hr, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  refine ⟨seal_free hf (hp.trans (Sub.of_join_left hj)), ?_, ?_⟩
  · intro a n task ℓ h
    exact (hk a n task ℓ h).elim
  · intro e he _
    rw [sealPart, fraction_zero] at hp
    exact excludes hp hr hj fun hm => Finset.mem_erase.mpr ⟨he, hm⟩

variable {w : Worker} {a : ℤ} {n i : ℕ} {task : Task} {k : Phase}

private theorem collect (ho : Owned w i (.collect a n task ℓ) p)
    (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p)) :
    Custody σ g s w.id w.credit (.collect a n task ℓ) := by
  obtain ⟨_, hr, hj⟩ := hf.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at hj
  obtain ⟨q, hq, hl⟩ := free_of_full hf (ho.certificate.trans (Sub.of_join_left hj))
  obtain ⟨d, _, rfl⟩ := hq
  have hmem : Slot.lock ℓ ∈ σ.slots.erase (.thr s) :=
    Finset.mem_erase.mpr ⟨by simp, Cfg.lock_mem_slots.mpr (FMap.mem_dom_of_eq_some hl)⟩
  obtain ⟨r, hr', hj'⟩ := hr.take hmem
  rw [Cfg.part_lock_of hl] at hj'
  -- Combine the thread and the deposit before looking at any other slot.
  obtain ⟨t, hpt, htz⟩ := join_assoc' hj hj'
  have hd : w.credit = d := seal_agree (ho.half.trans (Sub.of_join_left hpt)) (Sub.of_join_right hpt)
  subst d
  have hwhole : Sub (sealPart w.id w.credit 0) t := by
    obtain ⟨_, hs⟩ := ho.half
    obtain ⟨u, hu, hj⟩ := join_assoc hs hpt
    rw [join_func hu (join_seal w.id w.credit 0)] at hj
    exact Sub.of_join_right hj
  refine ⟨seal_free hf (hwhole.trans (Sub.of_join_left htz)), ?_, ?_⟩
  · intro a' n' task' ℓ' hk
    cases hk
    exact hl
  · intro e hs hℓ
    rw [sealPart, fraction_zero] at hwhole
    exact excludes hwhole hr' htz fun hm =>
      Finset.mem_erase.mpr ⟨hℓ a n task ℓ rfl, Finset.mem_erase.mpr ⟨hs, hm⟩⟩

theorem owned (ho : Owned w i k p) (hf : FitsAt sem σ g z) (ht : σ.pool.val s = some (v, p)) :
    Custody σ g s w.id w.credit k := by
  by_cases hk : ∃ a n task ℓ, k = .collect a n task ℓ
  · obtain ⟨a, n, task, ℓ, rfl⟩ := hk
    exact collect ho hf ht
  · have hn : ∀ a n task ℓ, k ≠ .collect a n task ℓ :=
      fun a n task ℓ h => hk ⟨a, n, task, ℓ, h⟩
    exact full hn (ho.full hn) hf ht

end SSA.LocalDivergence.Relay.Proofs.Custody
