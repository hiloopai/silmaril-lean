module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Thms
public import Silmaril.Prelude.PossibleString.Transform.Thms

@[expose] public section

namespace Silmaril.PossibleString.Footprint

open Silmaril.PossibleString

universe u

variable {α : Type u}

theorem ofSupport_topizeAll (p : Point α) :
    ofSupport (topizeAll p) = ofSupport p := by
  ext i
  by_cases hn : (p i).Nonempty
  · have hu : (Set.univ : Set α).Nonempty := ⟨Classical.choose hn, Set.mem_univ _⟩
    by_cases hs : (p i).Subsingleton <;>
      simp [ofSupport, topizeAll, all, guarded, topize, hn, hs, hu]
  · have he : p i = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simp [ofSupport, topizeAll, all, guarded, topize, he]

theorem ofSupport_determinizeAll_singletons (p : Point α) :
    ofSupport (determinizeAll p) = ofSet {i | ∃ x, p i = {x}} := by
  ext i
  rw [support_determinize]
  constructor
  · rintro ⟨hn, hs⟩
    rcases hn with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    ext y
    constructor
    · intro hy
      exact hs hy hx
    · intro hy
      have he : y = x := by simpa using hy
      simpa [he] using hx
  · rintro ⟨x, hx⟩
    simpa [hx]

theorem ofSupport_totalizeOn_nonempty [Nonempty α] (scope : Footprint) (p : Point α) :
    ofSupport (totalizeOn scope.cells p) = (ofSupport p ⊔ scope) := by
  ext i
  change (totalizeOn scope.cells p i).Nonempty ↔ (p i).Nonempty ∨ i ∈ scope.cells
  by_cases hi : i ∈ scope.cells
  · by_cases hn : (p i).Nonempty <;>
      simp [totalizeOn, guarded, totalize, hi, hn]
  · simp [totalizeOn, guarded, hi]

end Silmaril.PossibleString.Footprint
