module

public import Silmaril.Prelude.PossibleString.Footprint.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Set.Finite.Lattice

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.Footprint

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

variable {f g : Footprint}

theorem cells_iSup' {ι : Sort*} (p : ι → Footprint) :
    (⨆ i, p i).cells = ⋃ i, (p i).cells := by
  change (⋃ g ∈ Set.range p, g.cells) = _
  ext x
  simp

theorem cells_iInf' {ι : Sort*} (p : ι → Footprint) :
    (⨅ i, p i).cells = ⋂ i, (p i).cells := by
  change (⋂ g ∈ Set.range p, g.cells) = _
  ext x
  simp

private theorem mem_iSup_iff {ι : Sort*} {p : ι → Footprint} {x : Nat} :
    x ∈ ⨆ i, p i ↔ ∃ i, x ∈ p i := by
  change x ∈ (⨆ i, p i).cells ↔ _
  rw [cells_iSup']
  exact Set.mem_iUnion

private theorem disjoint_iff_forall {f g : Footprint} :
    Disjoint f g ↔ ∀ x ∈ f, x ∉ g := by
  rw [← disjoint_map_orderIso_iff orderIsoSet]
  exact Set.disjoint_left

theorem Tiles.eq_of_mem' {ι : Type*} {parts : ι → Footprint} {f : Footprint}
    (ht : Tiles parts f) {i j : ι} {x : Nat} (hi : x ∈ parts i) (hj : x ∈ parts j) : i = j := by
  by_contra hij
  exact disjoint_iff_forall.1 (ht.1 hij) x hi hj

theorem tiles_cond_iff' :
    Tiles (fun b : Bool => bif b then f else g) (f ⊔ g) ↔ Disjoint f g := by
  constructor
  · intro ht
    exact ht.1 (i := true) (j := false) (by decide)
  · intro hfg
    refine ⟨?_, ?_⟩
    · intro i j hij
      cases i <;> cases j
      · exact absurd rfl hij
      · exact hfg.symm
      · exact hfg
      · exact absurd rfl hij
    · rw [iSup_bool_eq]
      rfl

theorem tiles_inf_sdiff' (f s : Footprint) :
    Tiles (fun b : Bool => bif b then f ⊓ s else f \ s) f := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · exact disjoint_inf_sdiff.symm
    · exact disjoint_inf_sdiff
    · exact absurd rfl hij
  · rw [iSup_bool_eq]
    exact sup_inf_sdiff f s

theorem bounded_sup' (hf : f.Bounded) (hg : g.Bounded) : (f ⊔ g).Bounded := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨max n m, fun x hx => ?_⟩
  rcases hx with hx | hx
  · exact lt_of_lt_of_le (hn x hx) (le_max_left n m)
  · exact lt_of_lt_of_le (hm x hx) (le_max_right n m)

theorem finite_iff_bounded' : f.Finite ↔ f.Bounded := by
  constructor
  · intro hf
    obtain ⟨m, hm⟩ := hf.bddAbove
    exact ⟨m + 1, fun x hx => Nat.lt_succ_of_le (hm hx)⟩
  · rintro ⟨n, hn⟩
    exact (Set.finite_lt_nat n).subset fun x hx => hn x hx

end Silmaril.Proofs.Prelude.PossibleString.Footprint
