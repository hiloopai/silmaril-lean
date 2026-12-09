module

public import Silmaril.Formats.Compression.Lossless.Analysis.Length.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Length

/-! Laws of stored lengths. The minimum is `none` exactly when there is no
stored form, and otherwise the unique least stored length. Under the identity
codec it is the ordinary length. For a composite, stored lengths go through
the intermediate bytes. A counterexample shows that the minimum is not a
function of the intermediate length: two intermediates of equal length get
`some 0` and `none`. Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- Every nonempty predicate on naturals has a least element. -/
theorem exists_min {P : Nat → Prop} (h : ∃ n, P n) : ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.exists_min; assumption

/-- The least stored length is unique. -/
theorem isMinLength_unique {R : Rel α} {x : α} {m n : Nat} (hm : IsMinLength R x m) (hn : IsMinLength R x n) :
    m = n := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.isMinLength_unique <;> assumption

/-- No minimum exactly when there is no stored form. -/
theorem minLength_eq_none_iff (R : Rel α) (x : α) : minLength R x = none ↔ ¬ ∃ stored, R stored x := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.minLength_eq_none_iff

/-- `minLength` returns the least stored length. -/
theorem minLength_eq_some_iff (R : Rel α) (x : α) (n : Nat) : minLength R x = some n ↔ IsMinLength R x n := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.minLength_eq_some_iff

/-- Under the identity codec, the only stored length is the length. -/
theorem storedLength_identity (x : Bytes) (n : Nat) : StoredLength Rel.identity x n ↔ n = x.length := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.storedLength_identity

/-- Under the identity codec, the minimum stored length is the length. -/
theorem minLength_identity (x : Bytes) : minLength Rel.identity x = some x.length := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.minLength_identity

/-- Stored lengths of a composite go through the intermediate bytes. -/
theorem storedLength_andThen (R : Rel α) (C : Rel Bytes) (x : α) (n : Nat) :
    StoredLength (R.andThen C) x n ↔ ∃ mid, R mid x ∧ StoredLength C mid n := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.storedLength_andThen

/-- The minimum of a composite: attained through some intermediate, and below every second-stage length. -/
theorem isMinLength_andThen_iff (R : Rel α) (C : Rel Bytes) (x : α) (n : Nat) :
    IsMinLength (R.andThen C) x n ↔
      (∃ mid, R mid x ∧ StoredLength C mid n) ∧ ∀ mid, R mid x → ∀ m, StoredLength C mid m → n ≤ m := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.isMinLength_andThen_iff

/-- A larger relation has a smaller or equal minimum. -/
theorem isMinLength_mono {R S : Rel α} (le : ∀ stored x, R stored x → S stored x) {x : α} {m n : Nat}
    (hr : IsMinLength R x n) (hs : IsMinLength S x m) : m ≤ n := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Length.isMinLength_mono <;> assumption

/-- Intermediates of equal length need not have the same minimum: here one has minimum `some 0`
and the other has no stored form (`none`). -/
theorem minLength_not_of_length :
    ∃ C : Rel Bytes, C.Lawful ∧ ([0] : Bytes).length = ([1] : Bytes).length ∧
      minLength C [0] = some 0 ∧ minLength C [1] = none :=
  ⟨_, Proofs.Formats.Compression.Lossless.Analysis.Length.minLength_not_of_length⟩

end Silmaril.Formats.Compression.Lossless.Analysis
