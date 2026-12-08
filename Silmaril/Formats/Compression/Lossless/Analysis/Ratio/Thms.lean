module

public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio

/-! Ratio laws. `ratio` is undefined exactly at measure zero. A bound on every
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

end Silmaril.Formats.Compression.Lossless.Analysis
