module

public import Silmaril.Prelude.PossibleString.Footprint.Point.Defs
import Silmaril.Prelude.PossibleString.Footprint.Thms

/-! Proofs for `Silmaril.Prelude.PossibleString.Footprint.Point.Thms`. -/

public section

namespace Silmaril.Proofs.Prelude.PossibleString.FootprintPoint

open Silmaril.PossibleString Silmaril.PossibleString.Footprint

universe u

variable {α : Type u} {p q : Point α} {s : Footprint}

theorem restrict_eq_self_iff' : s.restrict p = p ↔ ofSupport p ≤ s := by
  constructor
  · intro h i ⟨x, hx⟩
    rw [← h] at hx
    exact hx.1
  · intro h
    funext i
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨h ⟨x, hx⟩, hx⟩⟩

theorem erase_eq_self_iff' : s.erase p = p ↔ Disjoint (ofSupport p) s := by
  rw [disjoint_iff_forall_mem]
  constructor
  · intro h i ⟨x, hx⟩
    rw [← h] at hx
    exact hx.1
  · intro h
    funext i
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨h i ⟨x, hx⟩, hx⟩⟩

private theorem patch_apply (q p : Point α) (i : Nat) :
    patch q p i = {x | ((q i).Nonempty ∧ x ∈ q i) ∨ (¬ (q i).Nonempty ∧ x ∈ p i)} := rfl

theorem ofSupport_patch' (q p : Point α) :
    ofSupport (patch q p) = ofSupport q ⊔ ofSupport p := by
  ext i
  show (patch q p i).Nonempty ↔ (q i).Nonempty ∨ (p i).Nonempty
  rw [patch_apply]
  by_cases h : (q i).Nonempty
  · simp [h]
  · simp [h, Set.nonempty_def]

theorem le_patch_right_of_disjoint' (h : Disjoint (ofSupport q) (ofSupport p)) :
    p ≤ patch q p := by
  intro i x hx
  have hq : i ∉ ofSupport q := fun hq => (disjoint_iff_forall_mem.1 h) i hq ⟨x, hx⟩
  exact Or.inr ⟨hq, hx⟩

theorem overwrite_eq_patch' (s : Footprint) (q p : Point α) :
    s.overwrite q p = patch (s.restrict q) (s.erase p) := by
  funext i
  ext x
  have key : (s.restrict q i).Nonempty ↔ i ∈ s ∧ (q i).Nonempty :=
    ⟨fun ⟨y, hs, hy⟩ => ⟨hs, y, hy⟩, fun ⟨hs, y, hy⟩ => ⟨y, hs, hy⟩⟩
  rw [patch_apply, Set.mem_ofPred_eq, key]
  simp only [overwrite, restrict, erase, Set.mem_ofPred_eq]
  by_cases hs : i ∈ s
  · by_cases hq : (q i).Nonempty
    · simp [hs, hq]
    · have hx : x ∉ q i := fun hx => hq ⟨x, hx⟩
      simp [hs, hx]
  · simp [hs]

theorem agreeOn_iff_restrict_eq' {p q : Point α} : AgreeOn s p q ↔ s.restrict p = s.restrict q := by
  constructor
  · intro h
    funext i
    ext x
    by_cases hi : i ∈ s
    · simp [restrict, hi, h i hi]
    · simp [restrict, hi]
  · intro h i hi
    have := congrFun h i
    ext x
    have hx := Set.ext_iff.1 this x
    simpa [restrict, hi] using hx

end Silmaril.Proofs.Prelude.PossibleString.FootprintPoint
