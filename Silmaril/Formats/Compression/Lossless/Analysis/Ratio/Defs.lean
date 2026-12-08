module

public import Silmaril.Formats.Compression.Lossless.Rel.Defs

/-! # Compression ratios

The ratio of one encoding is `stored.length / measure x`, for an explicit
plaintext measure `measure : α → Nat`. `Size` supplies a default measure, with
byte length for `Bytes`. Mathlib-free.

**Zero.** `ratio` is `none` exactly when the measure is zero. There is no
divide-by-zero convention.

**Bounds** are stated by cross-multiplication, `stored.length * q ≤ p * measure x`
for the bound `p / q`, so they need no division. At measure zero such a bound
forces `stored.length * q = 0`: an explicit reading, not a hidden convention.
Scopes that should exclude zero-measure plaintexts say so.

**Several encodings.** A lawful relation may give one plaintext many stored
forms, each with its own ratio. Two different quantifications are kept apart:

- `AllWithin`: every successful encoding of every scoped plaintext is within
  the bound;
- `SomeWithin`: every scoped plaintext has at least one encoding within the
  bound.

A ratio *distribution* needs more than a relation: a specified encoder or
choice of encoding, a law on plaintexts, and a treatment of failure and zero
measure. That is a separate module. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

/-- A default plaintext measure. -/
class Size (α : Type u) where
  size : α → Nat

/-- Byte plaintexts are measured by length. -/
instance : Size Bytes := ⟨List.length⟩

variable {α : Type u}

/-- The ratio of one encoding, `none` at measure zero. -/
def ratio (measure : α → Nat) (stored : Bytes) (x : α) : Option Rat :=
  if measure x = 0 then none else some ((stored.length : Rat) / (measure x : Rat))

/-- The ratio under the default measure. -/
def sizeRatio [Size α] (stored : Bytes) (x : α) : Option Rat := ratio Size.size stored x

/-- One encoding is within `p / q` (cross-multiplied). -/
def Within (measure : α → Nat) (p q : Nat) (stored : Bytes) (x : α) : Prop :=
  stored.length * q ≤ p * measure x

/-- Every successful encoding of every scoped plaintext is within `p / q`. -/
def AllWithin (R : Rel α) (measure : α → Nat) (scope : α → Prop) (p q : Nat) : Prop :=
  ∀ stored x, scope x → R stored x → Within measure p q stored x

/-- Every scoped plaintext has some encoding within `p / q`. -/
def SomeWithin (R : Rel α) (measure : α → Nat) (scope : α → Prop) (p q : Nat) : Prop :=
  ∀ x, scope x → ∃ stored, R stored x ∧ Within measure p q stored x

end Silmaril.Formats.Compression.Lossless.Analysis
