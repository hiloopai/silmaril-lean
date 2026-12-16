module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Readback

/-! All canonical packings satisfy the append condition. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V : Type} {μ : Mem n V} {a : View n}

private theorem dense (hm : ValidMem μ) (i : Fin n) :
    let ms := μ.filter (fun m => m.loc = i)
    ms.image (fun m => rank μ i m.time) = Finset.range ms.card := by
  intro ms
  let f := fun m : Msg n V => rank μ i m.time
  have inj : Set.InjOn f (↑ms) := by
    intro d hd m h eq
    obtain ⟨mem, loc⟩ := Finset.mem_filter.mp hd
    obtain ⟨mem', loc'⟩ := Finset.mem_filter.mp h
    exact occupied hm (ranks_rank μ) mem mem' (loc.trans loc'.symm) (by rwa [loc, loc'])
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro t hit
    obtain ⟨m, h, rfl⟩ := Finset.mem_image.mp hit
    apply Finset.mem_range.mpr
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun d hd => ?_, fun eq => ?_⟩
    · obtain ⟨hd, key, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd, key⟩
    · rw [← eq] at h
      exact lt_irrefl _ (Finset.mem_filter.mp h).2.2
  · exact le_of_eq ((Finset.card_range _).trans (Finset.card_image_iff.mpr inj).symm)

theorem compact_appends [Nominal ℕ V] {h : RA.WStore ℕ V}
    (rep : Represents (rank μ) μ a h) (i : Fin n) : Appends h.val n i.val := by
  obtain ⟨H, hist, data⟩ := rep.cells i
  refine ⟨_, H, rep.reader, hist, fun t _ free s old => ?_⟩
  let ms := μ.filter (fun m => m.loc = i)
  have slots (u : ℕ) : H.msg u ≠ none ↔ u < ms.card := by
    rw [← Finset.mem_range, ← dense rep.valid i, Finset.mem_image]
    constructor
    · intro hit
      obtain ⟨⟨_, _⟩, eq⟩ := Option.ne_none_iff_exists'.mp hit
      obtain ⟨m, mem, key, tm, _⟩ := (data _ _ _).mp eq
      exact ⟨m, Finset.mem_filter.mpr ⟨mem, key⟩, tm⟩
    · rintro ⟨m, hit, eq⟩ no
      obtain ⟨mem, key⟩ := Finset.mem_filter.mp hit
      have yes := (data _ _ _).mpr ⟨m, mem, key, eq, rfl, rfl⟩
      cases no.symm.trans yes
  exact ((slots _).mp old).trans_le (le_of_not_gt (fun lt => (slots _).mpr lt free))

end SSA.RARelease.Sequence.Proofs
