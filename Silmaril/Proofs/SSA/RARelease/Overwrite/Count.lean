module

public import Silmaril.SSA.RARelease.Overwrite.Defs

/-! All seven generating and concrete rules preserve the number of
local messages. Pulling timestamps cannot collapse two distinct
messages of a snapshot since their (location, start) pairs differ. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces
variable {n : ℕ} {V : Type} {s t : Trace n V} {xs ys : List (Transition n V)}
  {ms ds : List (Msg n V)}

def count (xs : List (Transition n V)) : ℕ := (xs.map fun u => u.2.card - u.1.card).sum

theorem append : count (xs ++ ys) = count xs + count ys := by simp [count]

private theorem subset_fresh (h : Fresh ms xs) (sub : ∀ m ∈ ds, m ∈ ms) : Fresh ds xs :=
  fun m hit => h m (sub m hit)

theorem add_count (h : Fresh ms xs) : count (adjoin ms xs) = count xs := by
  classical
  simp only [count, adjoin, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u hit
  have a : Disjoint ms.toFinset u.1 := Finset.disjoint_left.mpr fun m hm =>
    (h m (List.mem_toFinset.mp hm) u hit).1
  have b : Disjoint ms.toFinset u.2 := Finset.disjoint_left.mpr fun m hm =>
    (h m (List.mem_toFinset.mp hm) u hit).2
  simp [Finset.card_union_of_disjoint a, Finset.card_union_of_disjoint b]
  omega

private theorem unique_start {μ : Mem n V} (v : ValidMem μ) {d e : Msg n V}
    (hd : d ∈ μ) (he : e ∈ μ) (key : d.loc = e.loc) (same : d.start = e.start) : d = e := by
  by_contra ne
  rcases v.apart _ hd _ he key ne with low | high
  · exact (v.segment _ hd).not_ge (low.trans_eq same.symm)
  · exact (v.segment _ he).not_ge (high.trans_eq same)

private theorem pull_card (e : Msg n V) {μ ρ : Mem n V} (sub : μ ⊆ ρ) (ok : ValidMem ρ) :
    letI := Classical.decEq (Msg n V)
    (μ.image (pulled e)).card = μ.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro d hd m hm eq
  exact unique_start ok (sub hd) (sub hm) (by simpa [pulled] using congrArg Msg.loc eq)
    (by simpa [pulled] using congrArg Msg.start eq)

def Safe (xs : List (Transition n V)) : Prop :=
  ∀ u ∈ xs, ∃ ρ, u.1 ⊆ ρ ∧ u.2 ⊆ ρ ∧ ValidMem ρ

theorem pull_count (e : Msg n V) (h : Safe t.steps) : localCount (t.pulled e) = localCount t := by
  classical
  simp only [localCount, Trace.pulled, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u hit
  obtain ⟨ρ, a, b, ok⟩ := h u hit
  simp [pull_card e a ok, pull_card e b ok]

private theorem subset_safe {a w} (v : (Trace.mk a (xs ++ adjoin ms ys) w).Valid)
    (sub : ∀ m ∈ ds, m ∈ ms) : Safe (xs ++ adjoin ds ys) := by
  classical
  intro u h
  rcases List.mem_append.mp h with left | right
  · obtain ⟨_, ok, le⟩ := v.mem u (List.mem_append_left _ left)
    exact ⟨u.2, le, le_rfl, ok⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp right
  have mem : (ms.toFinset ∪ j.1, ms.toFinset ∪ j.2) ∈ adjoin ms ys :=
    List.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨_, ok, le⟩ := v.mem _ (List.mem_append_right xs mem)
  have inc : ds.toFinset ⊆ ms.toFinset := fun _ x => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp x))
  have both (μ : Mem n V) : ds.toFinset ∪ μ ⊆ ms.toFinset ∪ μ := Finset.union_subset_union inc le_rfl
  exact ⟨_, (both _).trans le, both _, ok⟩

theorem rule_count (r : Rule s t) (ok : s.Valid) : localCount s = localCount t := by
  cases r with
  | rewind | forward => rfl
  | stutter => simp [localCount]
  | @mumble _ xs ys _ μ θ ρ =>
    have x := Finset.card_le_card (ok.mem (μ, θ) (by simp)).2.2
    have y := Finset.card_le_card (ok.mem (θ, ρ) (by simp)).2.2
    simp only [localCount, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    dsimp at x y
    omega
  | loosen e d fresh _ _ _ _ _ =>
    change count (_ ++ _) = count (_ ++ _)
    rw [append, append, add_count (subset_fresh fresh (ds := [e]) (by simp)),
      add_count (subset_fresh fresh (ds := [d]) (by simp))]
  | expel d e _ fresh =>
    let m := {e with start := d.start}
    change count (_ ++ adjoin [m] _) = count (_ ++ _)
    rw [append, append, add_count (subset_fresh fresh (ds := [m]) (by simp [m])),
      add_count (subset_fresh fresh (ds := [d, e]) (by simp))]
  | condense d e _ _ fresh =>
    rw [pull_count _ (subset_safe ok (ds := [d]) (by simp))]
    change count (_ ++ _) = count (_ ++ _)
    rw [append, append, add_count fresh, add_count (subset_fresh fresh (ds := [d]) (by simp))]

end SSA.RARelease.Overwrite.Proofs
