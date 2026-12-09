module

public import Silmaril.Formats.Compression.Lossless.Analysis.Law.Defs

/-! # Aggregate compression ratio: ratio of expectations

Under a finite weighted plaintext law and a deterministic partial encoder, the
**aggregate ratio** is the weighted encoded length over the weighted plaintext
size:

  `Σ w · |enc x| / Σ w · size x`.

This is a ratio of expectations. It is **not** the mean of the pointwise
ratios `|enc x| / size x`, which is a different quantity (`Thms.aggregate_ne_mean`).
The pointwise ratio law is `Law`/`ratioLaw`.

- **Coverage** is required only on positive-weight entries (`Covers`).
  Zero-weight points never matter (`Thms.within_filter`).
- **Bounds** are cross-multiplied, `q · Σ w · |enc x| < p · Σ w · size x` for
  the strict bound under the rational threshold `p / q`. Both `0 < q` and a
  positive denominator `0 < Σ w · size x` are part of the statement. There is no
  division and no zero convention. Without `0 < q`, `q = 0` would make the strict
  bound hold for any encoded size (`Thms.q_zero_not_below`).
- **Naturality.** Weighted sums along a pushforward `law.map f` are the
  weighted sums of the restricted (pulled-back) encoder and measure. So a
  measure-preserving embedding (`size' ∘ f = size`, `enc' ∘ f = enc`) neither
  creates nor destroys a bound.
- `Measured α` packages a law with a measure. `Measured.Below` takes a partial
  encoder and `Measured.BelowTotal` a total one. For a total encoder, coverage
  is automatic.

Mathlib-free. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α : Type u}

/-- Encoded length, zero on failure (only used under coverage). -/
def encodedLength (enc : α → Option Bytes) (x : α) : Nat := ((enc x).map List.length).getD 0

/-- The encoder succeeds on every positive-weight entry. -/
def Covers (enc : α → Option Bytes) (law : Law α) : Prop := ∀ p ∈ law, 0 < p.2 → (enc p.1).isSome

instance (enc : α → Option Bytes) (law : Law α) : Decidable (Covers enc law) := by
  unfold Covers; infer_instance

/-- Weighted encoded length `Σ w · |enc x|`. -/
def weightedEncoded (enc : α → Option Bytes) (law : Law α) : Nat :=
  (List.map (fun p => p.2 * encodedLength enc p.1) law).sum

/-- Weighted plaintext size `Σ w · size x`. -/
def weightedSize (size : α → Nat) (law : Law α) : Nat := (List.map (fun p => p.2 * size p.1) law).sum

/-- Aggregate bound `≤ p / q` for a rational threshold (`0 < q`): coverage, a
positive denominator, and the cross-multiplied inequality. -/
def AggregateWithin (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p q : Nat) : Prop :=
  Covers enc law ∧ 0 < q ∧ 0 < weightedSize size law ∧ q * weightedEncoded enc law ≤ p * weightedSize size law

/-- Strict aggregate bound `< p / q` for a rational threshold (`0 < q`). -/
def AggregateBelow (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p q : Nat) : Prop :=
  Covers enc law ∧ 0 < q ∧ 0 < weightedSize size law ∧ q * weightedEncoded enc law < p * weightedSize size law

/-- The aggregate ratio as a rational: `none` without coverage or with a zero denominator. -/
def aggregateRatio (enc : α → Option Bytes) (size : α → Nat) (law : Law α) : Option Rat :=
  if Covers enc law ∧ weightedSize size law ≠ 0 then
    some ((weightedEncoded enc law : Rat) / (weightedSize size law : Rat))
  else none

/-- A finite weighted law with a plaintext measure. -/
structure Measured (α : Type u) where
  law : Law α
  size : α → Nat

/-- Strict aggregate bound for a partial encoder. -/
def Measured.Below (M : Measured α) (enc : α → Option Bytes) (p q : Nat) : Prop :=
  AggregateBelow enc M.size M.law p q

/-- Strict aggregate bound for a total encoder. -/
def Measured.BelowTotal (M : Measured α) (enc : α → Bytes) (p q : Nat) : Prop :=
  M.Below (fun x => some (enc x)) p q

/-- The encoder compresses the measured law: aggregate ratio strictly below `1`. -/
abbrev Measured.Compresses (M : Measured α) (enc : α → Option Bytes) : Prop := M.Below enc 1 1

/-- A total encoder compresses the measured law. -/
abbrev Measured.CompressesTotal (M : Measured α) (enc : α → Bytes) : Prop := M.BelowTotal enc 1 1

/-- Every entry of the law has positive weight. -/
def Measured.PositiveSupport (M : Measured α) : Prop := ∀ p ∈ M.law, 0 < p.2

/-- The positive-weight part of a measured law. -/
def Measured.positivePart (M : Measured α) : Measured α := ⟨M.law.filter fun p => 0 < p.2, M.size⟩

/-- Push a measured law forward along a map, with the target measure. -/
def Measured.map {β : Type u} (M : Measured α) (f : α → β) (size : β → Nat) : Measured β :=
  ⟨M.law.map f, size⟩

end Silmaril.Formats.Compression.Lossless.Analysis
