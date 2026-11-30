module

public import Silmaril.Logic.AnalyticalHierarchy.Defs

public section

namespace Silmaril.Proofs.Logic.AnalyticalHierarchy.Graph

open Silmaril.Logic.AnalyticalHierarchy.Graph

private theorem pair_lt_of_sum_lt {x y u v : ℕ} (h : x + y < u + v) :
    pair x y < pair u v := by
  have hle : x + y + 1 ≤ u + v := h
  have hsq := Nat.mul_le_mul hle hle
  have hexpand (a : ℕ) : (a + 1) * (a + 1) = a * a + a + a + 1 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]
  rw [hexpand] at hsq
  unfold pair
  omega

theorem pair_eq {x y u v : ℕ} (h : pair x y = pair u v) : x = u ∧ y = v := by
  have hsum : x + y = u + v := Nat.le_antisymm
    (Nat.le_of_not_gt fun hlt => (Nat.ne_of_lt (pair_lt_of_sum_lt hlt)) h.symm)
    (Nat.le_of_not_gt fun hlt => (Nat.ne_of_lt (pair_lt_of_sum_lt hlt)) h)
  unfold pair at h
  rw [hsum] at h
  constructor <;> omega

theorem mem_encode (f : ℕ → ℕ) (x y : ℕ) : pair x y ∈ encode f ↔ f x = y := by
  constructor
  · rintro ⟨u, h⟩
    obtain ⟨rfl, rfl⟩ := pair_eq h
    rfl
  · rintro rfl
    exact ⟨x, rfl⟩

theorem isGraph_encode (f : ℕ → ℕ) : IsGraph (encode f) := by
  refine ⟨fun x => ⟨f x, (mem_encode f x (f x)).mpr rfl⟩, ?_, ?_⟩
  · intro x y z hy hz
    exact ((mem_encode f x y).mp hy).symm.trans ((mem_encode f x z).mp hz)
  · rintro c ⟨x, hx⟩
    exact ⟨x, f x, hx⟩

theorem isGraph_iff (G : Set ℕ) : IsGraph G ↔ ∃ f, encode f = G := by
  constructor
  · rintro ⟨total, unique, coded⟩
    choose f hf using total
    refine ⟨f, ?_⟩
    apply Set.ext
    intro c
    constructor
    · rintro ⟨x, rfl⟩
      exact hf x
    · intro hc
      obtain ⟨x, y, rfl⟩ := coded c hc
      exact ⟨x, congrArg (pair x) (unique x y (f x) hc (hf x))⟩
  · rintro ⟨f, rfl⟩
    exact isGraph_encode f

end Silmaril.Proofs.Logic.AnalyticalHierarchy.Graph
