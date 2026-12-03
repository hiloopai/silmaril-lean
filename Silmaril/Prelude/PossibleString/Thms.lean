module

public import Silmaril.Prelude.PossibleString.Defs

/-! # Laws for set-valued indexed strings -/

@[expose] public section

namespace Silmaril.PossibleString

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

@[simp] theorem mem_support (p : Point α) (i : Nat) : i ∈ support p ↔ (p i).Nonempty := Iff.rfl

theorem finiteSupport_iff (p : Point α) : FiniteSupport p ↔ (support p).Finite := Iff.rfl

theorem map_mono {f : α → β} {p q : Point α} (h : p ≤ q) : map f p ≤ map f q := by
  intro i y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, h i hx, rfl⟩

theorem product_mono {p r : Point α} {q s : Point β} (hp : p ≤ r) (hq : q ≤ s) :
    product p q ≤ product r s := by
  intro i x hx
  rcases hx with ⟨hx, hy⟩
  exact ⟨hp i hx, hq i hy⟩

theorem productMap_mono {f : α → β → γ} {p r : Point α} {q s : Point β} (hp : p ≤ r) (hq : q ≤ s) :
    productMap f p q ≤ productMap f r s := map_mono (product_mono hp hq)

theorem singleton_mem (i j : Nat) (x : α) : x ∈ singleton i x j ↔ i = j := by
  simp [singleton]

theorem singleton_le_iff {i : Nat} {x : α} {p : Point α} : singleton i x ≤ p ↔ x ∈ p i := by
  constructor
  · intro h
    exact h i (by simp [singleton])
  · intro h j y hy
    by_cases e : i = j
    · subst j
      have ey : y = x := by simpa [singleton] using hy
      subst y
      exact h
    · simp [singleton, e] at hy

@[simp] theorem pointInf_apply (p q : Point α) (i : Nat) : pointInf p q i = p i ∩ q i := rfl

@[simp] theorem pointSup_apply (p q : Point α) (i : Nat) : pointSup p q i = p i ∪ q i := rfl

@[simp] theorem empty_apply (i : Nat) : empty (α := α) i = ∅ := rfl

end Silmaril.PossibleString
