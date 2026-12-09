module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio

/-! Ratio laws. `Within` carries the guard `0 < q`; under it and a positive measure
they are exactly the rational comparison `ratio ≤ p / q` (`within_iff_rat`). `ratio` is undefined exactly at measure zero. A bound on every
encoding gives some bounded encoding wherever the relation covers. The
converse fails, even for lawful codes: a plaintext can have one short and one
long encoding. Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- The ratio is undefined exactly at measure zero. -/
theorem ratio_eq_none_iff (measure : α → Nat) (stored : Bytes) (x : α) :
    ratio measure stored x = none ↔ measure x = 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.ratio_eq_none_iff

/-- At positive measure, the ratio is the quotient. -/
theorem ratio_of_pos {measure : α → Nat} {x : α} (pos : measure x ≠ 0) (stored : Bytes) :
    ratio measure stored x = some ((stored.length : Rat) / (measure x : Rat)) := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.ratio_of_pos; assumption

/-- Bounding every encoding gives a bounded encoding wherever the relation covers. -/
theorem someWithin_of_allWithin {R : Rel α} {measure : α → Nat} {scope : α → Prop} {p q : Nat}
    (all : AllWithin R measure scope p q) (covers : R.Covers scope) : SomeWithin R measure scope p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.someWithin_of_allWithin <;> assumption

/-- `AllWithin` is inherited by smaller relations and scopes. -/
theorem allWithin_mono {R S : Rel α} {measure : α → Nat} {scope scope' : α → Prop} {p q : Nat}
    (le : ∀ stored x, R stored x → S stored x) (sub : ∀ x, scope' x → scope x)
    (all : AllWithin S measure scope p q) : AllWithin R measure scope' p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.allWithin_mono <;> assumption

/-- `SomeWithin` is inherited by larger relations and smaller scopes. -/
theorem someWithin_mono {R S : Rel α} {measure : α → Nat} {scope scope' : α → Prop} {p q : Nat}
    (le : ∀ stored x, R stored x → S stored x) (sub : ∀ x, scope' x → scope x)
    (some : SomeWithin R measure scope p q) : SomeWithin S measure scope' p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.someWithin_mono <;> assumption

/-- Some bounded encoding does not bound every encoding, even for a lawful code. -/
theorem someWithin_not_allWithin :
    ∃ R : Rel Bytes, R.Lawful ∧ SomeWithin R List.length (· = [0]) 1 1 ∧
      ¬ AllWithin R List.length (· = [0]) 1 1 :=
  ⟨_, Proofs.Formats.Compression.Lossless.Analysis.Ratio.someWithin_not_allWithin⟩

/-- Under the guards, `Within` is the rational comparison of the ratio with `p / q`. -/
theorem within_iff_rat {measure : α → Nat} {p q : Nat} {stored : Bytes} {x : α} (hq : 0 < q)
    (hm : 0 < measure x) :
    Within measure p q stored x ↔ (stored.length : Rat) / measure x ≤ (p : Rat) / q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.within_iff_rat <;> assumption

/-- A zero denominator `q` never gives a bound. -/
theorem q_zero_not_within (measure : α → Nat) (p : Nat) (stored : Bytes) (x : α) : ¬ Within measure p 0 stored x := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.q_zero_not_within

/-- Regression: with `q = 0`, the bare inequality would accept a 100-byte encoding of a size-1 plaintext. -/
theorem within_q_zero_regression :
    (List.replicate 100 (0 : UInt8)).length * 0 ≤ 1 * (fun _ : Bytes => 1) [] ∧
      ¬ Within (fun _ : Bytes => 1) 1 0 (List.replicate 100 0) [] := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.q_zero_regression

/-- `AllWithin` holds vacuously, at any threshold including `q = 0`, when no scoped plaintext has an encoding. -/
theorem allWithin_vacuous {R : Rel α} {measure : α → Nat} {scope : α → Prop}
    (none : ∀ stored x, scope x → ¬ R stored x) (p q : Nat) : AllWithin R measure scope p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.allWithin_vacuous; assumption

/-- On a nonempty scope, `SomeWithin` never holds at `q = 0`. -/
theorem someWithin_q_zero {R : Rel α} {measure : α → Nat} {scope : α → Prop} {x : α} (hx : scope x) (p : Nat) :
    ¬ SomeWithin R measure scope p 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Ratio.someWithin_q_zero; assumption

end Silmaril.Formats.Compression.Lossless.Analysis
