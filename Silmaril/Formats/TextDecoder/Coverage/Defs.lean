module

public import Silmaril.Formats.TextDecoder.Partial.Defs
public import Mathlib.Order.Interval.Set.Defs

/-!
# Character and text coverage

Coverage questions about a partial decoder `d : σ → Option Char` (or a text
decoder `σ → Option String`):

* `codes d : Set ℕ` — the code points (`Char.toNat`) of the covered characters.
* `CoversNul d` — U+0000 is covered.  Many formats cannot carry NUL; this is
  the predicate to check.
* `CoversText d s` — every character of `s` is covered.
* `CoversCodeRange d lo hi` — every Unicode scalar value `c` with
  `lo ≤ c.toNat ≤ hi` is covered.  Surrogate code points `U+D800..U+DFFF` are
  not `Char`s, so they are never required; `codes` never contains them.
* `CoversAllChars d` — every `Char` is covered.
* `textChars d` — the characters occurring in some output of a text decoder.

## Density of a set of naturals: endpoint semantics

All predicates are inclusions of Mathlib intervals, so the endpoints are
explicit:

| predicate | interval | meaning |
|-----------|----------|---------|
| `DenseBelow S N` | `Set.Iio N` | every `n < N` (half-open, `N` excluded) |
| `DenseBelowExceptZero S N` | `Set.Ioo 0 N` | every `0 < n < N` |
| `DenseOn S I` | `I` | every `n ∈ I`, for a specified interval `I` |
| `DenseOnIcc S lo hi` | `Set.Icc lo hi` | every `lo ≤ n ≤ hi` (closed) |
| `HasRun S len` | `Set.Ico lo (lo + len)` | *some* `len` consecutive members |

`DenseBelow S 0` and `HasRun S 0` hold trivially (empty intervals).
-/

@[expose] public section

namespace Silmaril.Formats.TextDecoder

variable {σ : Type}

/-! ## Density of sets of naturals -/

/-- Every `n < N` is in `S` (the half-open interval `[0, N)`). -/
def DenseBelow (S : Set ℕ) (N : ℕ) : Prop := Set.Iio N ⊆ S

/-- Every `n` with `0 < n < N` is in `S` (the open interval `(0, N)`). -/
def DenseBelowExceptZero (S : Set ℕ) (N : ℕ) : Prop := Set.Ioo 0 N ⊆ S

/-- `S` contains the specified interval `I`. -/
def DenseOn (S : Set ℕ) (I : Set ℕ) : Prop := I ⊆ S

/-- Every `n` with `lo ≤ n ≤ hi` is in `S` (the closed interval `[lo, hi]`). -/
def DenseOnIcc (S : Set ℕ) (lo hi : ℕ) : Prop := Set.Icc lo hi ⊆ S

/-- `S` contains `len` consecutive naturals `[lo, lo + len)` for some `lo`. -/
def HasRun (S : Set ℕ) (len : ℕ) : Prop := ∃ lo, Set.Ico lo (lo + len) ⊆ S

/-! ## Character coverage -/

/-- The code points of the characters a decoder covers. -/
def codes (d : σ → Option Char) : Set ℕ := Char.toNat '' covered d

/-- U+0000 (NUL) is covered. -/
def CoversNul (d : σ → Option Char) : Prop := Char.ofNat 0 ∈ covered d

/-- Every character of `s` is covered. -/
def CoversText (d : σ → Option Char) (s : String) : Prop := ∀ c ∈ s.toList, c ∈ covered d

/-- Every Unicode scalar value in the closed range `[lo, hi]` is covered. -/
def CoversCodeRange (d : σ → Option Char) (lo hi : ℕ) : Prop :=
  ∀ c : Char, c.toNat ∈ Set.Icc lo hi → c ∈ covered d

/-- Every character is covered. -/
def CoversAllChars (d : σ → Option Char) : Prop := ∀ c : Char, c ∈ covered d

/-- The Unicode scalar values, as naturals. -/
def scalarValues : Set ℕ := {n | n.isValidChar}

/-! ## Text coverage -/

/-- The characters occurring in some output of a text decoder. -/
def textChars (d : σ → Option String) : Set Char := {c | ∃ t ∈ covered d, c ∈ t.toList}

/-- Some output of a text decoder contains NUL. -/
def TextCoversNul (d : σ → Option String) : Prop := Char.ofNat 0 ∈ textChars d

end Silmaril.Formats.TextDecoder
