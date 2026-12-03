module

import Silmaril.Prelude.PossibleString.Footprint

namespace Silmaril.PossibleString.Footprint.Tests

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

/-! Address zero is an ordinary address, and the empty footprint is not `single 0`. -/

example : (0 : Nat) ∈ single 0 := rfl
example : (0 : Nat) ∉ (⊥ : Footprint) := not_mem_bot
example : single 0 ≠ ⊥ := single_ne_bot 0
example : (single 0).BoundedBy 1 := by simp
example : ¬ (single 0).BoundedBy 0 := by simp
example : (⊥ : Footprint).BoundedBy 0 := by simp

/-! A footprint with a hole: `{0, 2}` does not contain `1`. -/

example : (1 : Nat) ∉ ofFinset {0, 2} := by simp
example : (2 : Nat) ∈ ofFinset {0, 2} := by simp
example : Disjoint (ofFinset {0, 2}) (single 1) := by simp
example : Touches (ofFinset {0, 2}) (ofFinset {2, 3}) := ⟨2, by simp, by simp⟩
example : ¬ Touches (ofFinset {0, 2}) (ofFinset {1, 3}) := by
  rw [not_touches_iff_disjoint, disjoint_ofFinset]
  decide
example : ofFinset {0, 2} ⊔ single 1 = ofFinset {0, 1, 2} := by
  ext x; simp; omega
example : (ofFinset {0, 2}).BoundedBy 3 := by
  intro x hx; simp at hx; omega

/-! `Touches` means a shared address, not adjacency: `{0, 1, 2}` and `{3, 4}` meet end
to end but share no address, so they are disjoint and do not touch. -/

example : ¬ Touches (ofFinset {0, 1, 2}) (ofFinset {3, 4}) := by
  rw [not_touches_iff_disjoint, disjoint_ofFinset]
  decide
example : Touches (ofFinset {0, 1, 2}) (ofFinset {2, 3}) := ⟨2, by simp, by simp⟩

/-! Tilings: a scope splits a footprint into inside and outside parts. -/

example : Tiles (fun b : Bool => bif b then ofFinset {0, 2} ⊓ single 2
    else ofFinset {0, 2} \ single 2) (ofFinset {0, 2}) :=
  tiles_inf_sdiff _ _

example : Tiles (fun b : Bool => bif b then single 0 else single 1) (ofFinset {0, 1}) := by
  have hu : ofFinset {0, 1} = single 0 ⊔ single 1 := by ext x; simp
  rw [hu]
  exact tiles_cond_iff.2 (by simp)

/-! Membership of the finite constructors is decided. -/

example : (1 : Nat) ∉ ofFinset {0, 2} := by decide
example : (0 : Nat) ∈ single 0 := by decide

/-! Finiteness and bounds. -/

example : (ofFinset {0, 2}).Finite := finite_ofFinset _
example : (ofFinset {0, 2}).Bounded := finite_iff_bounded.1 (finite_ofFinset _)
example : ¬ (⊤ : Footprint).Bounded := fun h => not_finite_top (finite_iff_bounded.2 h)

-- Sparse addresses far above `2^64` are not enumerated.
example : (2 ^ 64 + 5 : Nat) ∈ ofFinset {2 ^ 64 + 5} := by simp
example : (single (2 ^ 64)).BoundedBy (2 ^ 64 + 1) := by simp

end Silmaril.PossibleString.Footprint.Tests
