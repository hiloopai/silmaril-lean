module

public import Silmaril.Proofs.SSA.RARelease.Overwrite.Count

/-! Tighten preserves, Absorb removes one and Dilute adds one local message. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces

variable {n : ℕ} {V : Type} {s : Site n V} {d e : Msg n V}

private theorem fill_count (ms : List (Msg n V)) (fresh : ∀ m ∈ ms, s.fresh m) :
    letI := Classical.decEq (Msg n V)
    localCount (s.fill ms) = count s.pre + (ms.toFinset.card + s.rest.card - s.before.card) +
      count s.post := by
  classical
  have h : Fresh ms s.post := fun _ hit => (fresh _ hit).2
  have disj := Finset.disjoint_left.mpr fun m (hit : m ∈ ms.toFinset) =>
    (fresh m (List.mem_toFinset.mp hit)).1
  change count (s.pre ++ (s.before, ms.toFinset ∪ s.rest) :: adjoin ms s.post) = _
  rw [append]
  change count s.pre + ((ms.toFinset ∪ s.rest).card - s.before.card + count (adjoin ms s.post)) = _
  rw [add_count h, Finset.card_union_of_disjoint disj, Nat.add_assoc]

private theorem subset_fill {ms ds : List (Msg n V)} (ok : (s.fill ms).Valid)
    (sub : ∀ m ∈ ds, m ∈ ms) : Safe (s.fill ds).steps := by
  classical
  have inc : ds.toFinset ⊆ ms.toFinset := fun _ x => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp x))
  have both (μ : Mem n V) : ds.toFinset ∪ μ ⊆ ms.toFinset ∪ μ := Finset.union_subset_union inc le_rfl
  intro j hit
  rcases List.mem_append.mp hit with pre | rest
  · obtain ⟨_, good, le⟩ := ok.mem j (List.mem_append_left _ pre)
    exact ⟨_, le, le_rfl, good⟩
  rcases List.mem_cons.mp rest with rfl | post
  · obtain ⟨_, good, le⟩ := ok.mem (s.before, ms.toFinset ∪ s.rest) (by simp [Site.fill])
    exact ⟨_, le, both s.rest, good⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp post
  have mem : (ms.toFinset ∪ u.1, ms.toFinset ∪ u.2) ∈ adjoin ms s.post :=
    List.mem_map.mpr ⟨u, hu, rfl⟩
  obtain ⟨_, good, le⟩ := ok.mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ mem))
  exact ⟨_, (both _).trans le, both _, good⟩

private theorem distinct (dov : Dovetail d e) : d ≠ e :=
  fun same => dov.2.2.2.2.ne (dov.2.1.symm.trans (congrArg Msg.time same))

private theorem size (ok : (s.fill [d, e]).Valid) (new : e ∉ s.before) :
    s.before.card ≤ 1 + s.rest.card := by
  classical
  have sub := (ok.mem (s.before, [d, e].toFinset ∪ s.rest) (by simp [Site.fill])).2.2
  have inc : s.before ⊆ insert d s.rest := by
    intro m h
    have hm := sub h
    have ne : m ≠ e := fun eq => new (eq ▸ h)
    simpa [ne] using hm
  exact (Finset.card_le_card inc).trans ((Finset.card_insert_le ..).trans_eq (Nat.add_comm ..))

theorem tighten_count (fd : s.fresh d) (fe : s.fresh e) :
    localCount (s.fill [d]) = localCount (s.fill [e]) := by
  classical
  rw [fill_count _ (by simpa), fill_count _ (by simpa)]
  simp

theorem absorb_count (ok : (s.fill [d, e]).Valid) (fd : s.fresh d) (fe : s.fresh e)
    (fm : s.fresh {e with start := d.start}) (new : e ∉ s.before) (dov : Dovetail d e) :
    localCount (s.fill [d, e]) = localCount (s.fill [{e with start := d.start}]) + 1 := by
  classical
  have le := size ok new
  rw [fill_count _ (by simp [fd, fe]), fill_count _ (by simpa)]
  simp [distinct dov]
  omega

theorem dilute_count (ok : (s.fill [d, e]).Valid) (fd : s.fresh d) (fe : s.fresh e)
    (new : e ∉ s.before) (dov : Dovetail d e) :
    localCount (s.fill [d, e]) = localCount ((s.fill [d]).pulled e) + 1 := by
  classical
  rw [pull_count _ (subset_fill ok (ds := [d]) (by simp))]
  have le := size ok new
  rw [fill_count _ (by simp [fd, fe]), fill_count _ (by simpa)]
  simp [distinct dov]
  omega

end SSA.RARelease.Overwrite.Proofs
