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

theorem rat_lt_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b < (c : Rat) / d ↔ a * d < c * b := by
  have hb' : (0 : Rat) < b := by exact_mod_cast hb
  have hd' : (0 : Rat) < d := by exact_mod_cast hd
  rw [Rat.div_lt_iff hb', Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ (b : Rat), ← Rat.mul_assoc, ← Rat.div_def,
    Rat.lt_div_iff hd']
  rw [← Rat.natCast_mul, ← Rat.natCast_mul]
  exact Rat.natCast_lt_natCast

theorem rat_le_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (a : Rat) / b ≤ (c : Rat) / d ↔ a * d ≤ c * b := by
  rw [← Decidable.not_iff_not, Rat.not_le, Nat.not_le, rat_lt_iff hd hb]

theorem within_iff_rat {measure : α → Nat} {p q : Nat} {stored : Bytes} {x : α} (hq : 0 < q)
    (hm : 0 < measure x) :
    Within measure p q stored x ↔ (stored.length : Rat) / measure x ≤ (p : Rat) / q := by
  rw [rat_le_iff hm hq]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hq, h⟩

theorem q_zero_not_within (measure : α → Nat) (p : Nat) (stored : Bytes) (x : α) : ¬ Within measure p 0 stored x :=
  fun h => Nat.lt_irrefl 0 h.1

theorem q_zero_regression :
    (List.replicate 100 (0 : UInt8)).length * 0 ≤ 1 * (fun _ : Bytes => 1) [] ∧
      ¬ Within (fun _ : Bytes => 1) 1 0 (List.replicate 100 0) [] := by
  exact ⟨Nat.zero_le _, q_zero_not_within _ _ _ _⟩

theorem allWithin_vacuous {R : Rel α} {measure : α → Nat} {scope : α → Prop}
    (none : ∀ stored x, scope x → ¬ R stored x) (p q : Nat) : AllWithin R measure scope p q :=
  fun stored x hx h => absurd h (none stored x hx)

theorem someWithin_q_zero {R : Rel α} {measure : α → Nat} {scope : α → Prop} {x : α} (hx : scope x) (p : Nat) :
    ¬ SomeWithin R measure scope p 0 := by
  intro h
  obtain ⟨_, _, w⟩ := h x hx
  exact Nat.lt_irrefl 0 w.1

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio
