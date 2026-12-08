module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Stored lengths induced by a code

- `StoredLength R x n`: the code `R` has a stored form of `x` with exactly `n`
  bytes. This is a relation: a plaintext can have many stored lengths, or
  none.
- `IsMinLength R x n`: `n` is the least stored length of `x`.
- `minLength R x : Option Nat`: the least stored length, or `none` when `x`
  has no stored form at all. It is noncomputable in general (classical).

For a composite `R.andThen C`, stored lengths are characterized through the
intermediate bytes (`Thms.storedLength_andThen`), never by composing scalar
sizes. Two intermediates of equal length can have different minimum stored
lengths under the second codec. Mathlib-free. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- `R` has a stored form of `x` with exactly `n` bytes. -/
def StoredLength (R : Rel α) (x : α) (n : Nat) : Prop := ∃ stored, R stored x ∧ stored.length = n

/-- `n` is the least stored length of `x`. -/
def IsMinLength (R : Rel α) (x : α) (n : Nat) : Prop :=
  StoredLength R x n ∧ ∀ m, StoredLength R x m → n ≤ m

open Classical in
/-- The least stored length, or `none` when there is no stored form. -/
noncomputable def minLength (R : Rel α) (x : α) : Option Nat :=
  if h : ∃ n, IsMinLength R x n then some (Classical.choose h) else none

end Silmaril.Formats.Compression.Lossless.Analysis
