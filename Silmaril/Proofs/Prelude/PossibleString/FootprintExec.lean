module

public import Silmaril.Prelude.PossibleString.Footprint.Exec.Defs
import Silmaril.Prelude.PossibleString.Footprint.Point.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Exec.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintExec

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

universe u

variable {α : Type u} {m : Nat → Option α} {i : Nat}

private theorem ofReader_apply_none (h : m i = none) : ofReader m i = ∅ := by
  ext x; simp [ofReader, h]

theorem mem_ofSupport_ofReader' : i ∈ ofSupport (ofReader m) ↔ (m i).isSome := by
  rw [mem_ofSupport]
  cases h : m i
  · simp [ofReader_apply_none h]
  · exact iff_of_true ⟨_, h⟩ rfl

theorem ofReader_patchReader' (q p : Nat → Option α) :
    ofReader (patchReader q p) = patch (ofReader q) (ofReader p) := by
  funext i
  cases hq : q i
  · rw [patch_apply_of_eq_empty (ofReader_apply_none hq)]
    show {x | (q i).or (p i) = some x} = _
    rw [hq]; rfl
  · rw [patch_apply_of_nonempty ⟨_, hq⟩]
    show {x | (q i).or (p i) = some x} = {x | q i = some x}
    rw [hq]; rfl

end Silmaril.Proofs.Prelude.PossibleString.FootprintExec
