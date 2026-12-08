module

public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Aggregate

/-! Laws of the aggregate ratio. Bounds carry the guard `0 < q`. Under it,
coverage and a positive denominator, they are exactly the rational comparison
of the aggregate ratio with `p / q` (`aggregateBelow_iff_rat`, `aggregateWithin_iff_rat`).

- **Naturality.** Along a pushforward `law.map f`, weighted sums, coverage and
  bounds are those of the pulled-back encoder and measure. A
  measure-preserving embedding therefore neither creates nor destroys a bound.
- **Zero weights.** Restricting to positive-weight entries changes nothing.
- **Total encoders.** Coverage is automatic.
- **Not pointwise.** An aggregate bound need not hold for every encoding. The
  aggregate ratio (ratio of expectations) differs from the mean of the
  pointwise ratios.

Mathlib-free. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α β : Type u}

/-- Weighted encoded length along a pushforward. -/
theorem weightedEncoded_map (f : α → β) (enc : β → Option Bytes) (law : Law α) :
    weightedEncoded enc (law.map f) = weightedEncoded (fun x => enc (f x)) law := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.weightedEncoded_map

/-- Weighted size along a pushforward. -/
theorem weightedSize_map (f : α → β) (size : β → Nat) (law : Law α) :
    weightedSize size (law.map f) = weightedSize (fun x => size (f x)) law := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.weightedSize_map

/-- Coverage along a pushforward is coverage of the restricted encoder. -/
theorem covers_map_iff (f : α → β) (enc : β → Option Bytes) (law : Law α) :
    Covers enc (law.map f) ↔ Covers (fun x => enc (f x)) law := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.covers_map_iff

/-- Strict bounds along a pushforward are bounds of the restriction. -/
theorem below_map_iff (f : α → β) (enc : β → Option Bytes) (size : β → Nat) (law : Law α) (p q : Nat) :
    AggregateBelow enc size (law.map f) p q ↔ AggregateBelow (fun x => enc (f x)) (fun x => size (f x)) law p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.below_map_iff

/-- Non-strict bounds along a pushforward are bounds of the restriction. -/
theorem within_map_iff (f : α → β) (enc : β → Option Bytes) (size : β → Nat) (law : Law α) (p q : Nat) :
    AggregateWithin enc size (law.map f) p q ↔
      AggregateWithin (fun x => enc (f x)) (fun x => size (f x)) law p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.within_map_iff

/-- A measure- and encoder-preserving embedding neither creates nor destroys a strict bound. -/
theorem below_embed_iff {f : α → β} {enc : α → Option Bytes} {enc' : β → Option Bytes}
    {size : α → Nat} {size' : β → Nat} (henc : ∀ x, enc' (f x) = enc x) (hsize : ∀ x, size' (f x) = size x)
    (law : Law α) (p q : Nat) :
    AggregateBelow enc' size' (law.map f) p q ↔ AggregateBelow enc size law p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.below_embed_iff <;> assumption

/-- Zero-weight entries do not affect a strict bound. -/
theorem below_filter_iff (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p q : Nat) :
    AggregateBelow enc size (law.filter fun p => 0 < p.2) p q ↔ AggregateBelow enc size law p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.below_filter_iff

/-- A total encoder covers every law. -/
theorem covers_total (enc : α → Bytes) (law : Law α) : Covers (fun x => some (enc x)) law := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.covers_total

/-- For a total encoder, the strict bound is a positive denominator and the inequality. -/
theorem Measured.belowTotal_iff (M : Measured α) (enc : α → Bytes) (p q : Nat) :
    M.BelowTotal enc p q ↔
      0 < q ∧ 0 < weightedSize M.size M.law ∧
        q * weightedEncoded (fun x => some (enc x)) M.law < p * weightedSize M.size M.law := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.belowTotal_iff

/-- A strict bound gives the non-strict one. -/
theorem within_of_below {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (h : AggregateBelow enc size law p q) : AggregateWithin enc size law p q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.within_of_below; assumption

/-- An aggregate bound need not hold for each encoding. -/
theorem aggregate_not_pointwise :
    ∃ (law : Law Nat) (enc : Nat → Option Bytes), AggregateWithin enc id law 1 2 ∧ ¬ Within id 1 2 [0] 1 :=
  ⟨_, _, Proofs.Formats.Compression.Lossless.Analysis.Aggregate.aggregate_not_pointwise⟩

/-- The aggregate ratio (here `1/2`) is not the mean of the pointwise ratios (here `2/3`). -/
theorem aggregate_ne_mean :
    ∃ (law : Law Nat) (enc : Nat → Option Bytes), aggregateRatio enc id law = some (1 / 2) ∧
      ((1 : Rat) / 1 + 1 / 3) / 2 = 2 / 3 ∧ (1 / 2 : Rat) ≠ 2 / 3 :=
  ⟨_, _, Proofs.Formats.Compression.Lossless.Analysis.Aggregate.aggregate_ne_mean⟩

/-- The positive part has positive support. -/
theorem Measured.positivePart_support (M : Measured α) : M.positivePart.PositiveSupport :=
  fun _ hp => by simpa using (List.mem_filter.mp hp).2

/-- Strict bounds see only the positive part. -/
theorem Measured.below_positivePart_iff (M : Measured α) (enc : α → Option Bytes) (p q : Nat) :
    M.positivePart.Below enc p q ↔ M.Below enc p q :=
  below_filter_iff enc M.size M.law p q

/-- Under positive support, coverage is success on every entry. -/
theorem Measured.covers_iff_of_support {M : Measured α} (support : M.PositiveSupport) (enc : α → Option Bytes) :
    Covers enc M.law ↔ ∀ p ∈ M.law, (enc p.1).isSome :=
  ⟨fun h p hp => h p hp (support p hp), fun h p hp _ => h p hp⟩

/-- Under the guards, the strict bound is the rational comparison of the aggregate ratio with `p / q`. -/
theorem aggregateBelow_iff_rat {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (covers : Covers enc law) (hq : 0 < q) (hs : 0 < weightedSize size law) :
    AggregateBelow enc size law p q ↔
      (weightedEncoded enc law : Rat) / weightedSize size law < (p : Rat) / q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.below_iff_rat <;> assumption

/-- Under the guards, the non-strict bound is the rational comparison with `p / q`. -/
theorem aggregateWithin_iff_rat {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (covers : Covers enc law) (hq : 0 < q) (hs : 0 < weightedSize size law) :
    AggregateWithin enc size law p q ↔
      (weightedEncoded enc law : Rat) / weightedSize size law ≤ (p : Rat) / q := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.within_iff_rat <;> assumption

/-- A zero denominator `q` never gives a strict bound. -/
theorem q_zero_not_below (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p : Nat) :
    ¬ AggregateBelow enc size law p 0 := by
  apply Proofs.Formats.Compression.Lossless.Analysis.Aggregate.q_zero_not_below

/-- Regression: with `q = 0` the bare strict inequality would accept a 100-byte
encoding of a size-1 plaintext. The guarded bound rejects it, both at `1 / 0`
and at the genuine threshold `1 / 1`. -/
theorem q_zero_regression :
    ∃ (enc : Nat → Option Bytes) (law : Law Nat),
      0 * weightedEncoded enc law < 1 * weightedSize id law ∧
        ¬ AggregateBelow enc id law 1 0 ∧ ¬ AggregateBelow enc id law 1 1 :=
  ⟨_, _, Proofs.Formats.Compression.Lossless.Analysis.Aggregate.q_zero_regression⟩

end Silmaril.Formats.Compression.Lossless.Analysis
