module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

theorem ratio_eq_none_iff (measure : α → Nat) (stored : Bytes) (x : α) :
    ratio measure stored x = none ↔ measure x = 0 := by
  unfold ratio; split <;> simp_all

theorem ratio_of_pos {measure : α → Nat} {x : α} (pos : measure x ≠ 0) (stored : Bytes) :
    ratio measure stored x = some ((stored.length : Rat) / (measure x : Rat)) := by
  unfold ratio; simp [pos]

theorem someWithin_of_allWithin {R : Rel α} {measure : α → Nat} {scope : α → Prop} {p q : Nat}
    (all : AllWithin R measure scope p q) (covers : R.Covers scope) : SomeWithin R measure scope p q := by
  intro x hx
  obtain ⟨stored, h⟩ := covers x hx
  exact ⟨stored, h, all stored x hx h⟩

theorem allWithin_mono {R S : Rel α} {measure : α → Nat} {scope scope' : α → Prop} {p q : Nat}
    (le : ∀ stored x, R stored x → S stored x) (sub : ∀ x, scope' x → scope x)
    (all : AllWithin S measure scope p q) : AllWithin R measure scope' p q :=
  fun stored x hx h => all stored x (sub x hx) (le stored x h)

theorem someWithin_mono {R S : Rel α} {measure : α → Nat} {scope scope' : α → Prop} {p q : Nat}
    (le : ∀ stored x, R stored x → S stored x) (sub : ∀ x, scope' x → scope x)
    (some : SomeWithin R measure scope p q) : SomeWithin S measure scope' p q := by
  intro x hx
  obtain ⟨stored, h, w⟩ := some x (sub x hx)
  exact ⟨stored, le stored x h, w⟩

/-- A lawful code with one short and one long encoding of the same plaintext. -/
def twoEncodings : Rel Bytes := fun stored x => x = [0] ∧ (stored = [] ∨ stored = [0, 0])

theorem someWithin_not_allWithin :
    twoEncodings.Lawful ∧ SomeWithin twoEncodings List.length (· = [0]) 1 1 ∧
      ¬ AllWithin twoEncodings List.length (· = [0]) 1 1 := by
  refine ⟨fun hx hy => hx.1.trans hy.1.symm, ?_, ?_⟩
  · rintro x rfl
    exact ⟨[], ⟨rfl, Or.inl rfl⟩, by simp [Within]⟩
  · intro all
    have := all [0, 0] [0] rfl ⟨rfl, Or.inr rfl⟩
    simp [Within] at this

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio
