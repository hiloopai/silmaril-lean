module

public import Silmaril.Formats.Compression.Lossless.Analysis.Aggregate.Defs
public import Silmaril.Formats.Compression.Lossless.Analysis.Ratio.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Ratio

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Aggregate

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u

variable {α β : Type u}

theorem weightedEncoded_map (f : α → β) (enc : β → Option Bytes) (law : Law α) :
    weightedEncoded enc (law.map f) = weightedEncoded (fun x => enc (f x)) law := by
  simp [Law.map, weightedEncoded, encodedLength, Function.comp_def]

theorem weightedSize_map (f : α → β) (size : β → Nat) (law : Law α) :
    weightedSize size (law.map f) = weightedSize (fun x => size (f x)) law := by
  simp [Law.map, weightedSize, Function.comp_def]

theorem covers_map_iff (f : α → β) (enc : β → Option Bytes) (law : Law α) :
    Covers enc (law.map f) ↔ Covers (fun x => enc (f x)) law := by
  unfold Covers Law.map
  constructor
  · intro h p hp pos
    exact h _ (List.mem_map.mpr ⟨p, hp, rfl⟩) pos
  · intro h q hq pos
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact h p hp pos

theorem below_map_iff (f : α → β) (enc : β → Option Bytes) (size : β → Nat) (law : Law α) (p q : Nat) :
    AggregateBelow enc size (law.map f) p q ↔ AggregateBelow (fun x => enc (f x)) (fun x => size (f x)) law p q := by
  unfold AggregateBelow
  rw [covers_map_iff, weightedEncoded_map, weightedSize_map]

theorem within_map_iff (f : α → β) (enc : β → Option Bytes) (size : β → Nat) (law : Law α) (p q : Nat) :
    AggregateWithin enc size (law.map f) p q ↔
      AggregateWithin (fun x => enc (f x)) (fun x => size (f x)) law p q := by
  unfold AggregateWithin
  rw [covers_map_iff, weightedEncoded_map, weightedSize_map]

theorem below_embed_iff {f : α → β} {enc : α → Option Bytes} {enc' : β → Option Bytes}
    {size : α → Nat} {size' : β → Nat} (henc : ∀ x, enc' (f x) = enc x) (hsize : ∀ x, size' (f x) = size x)
    (law : Law α) (p q : Nat) :
    AggregateBelow enc' size' (law.map f) p q ↔ AggregateBelow enc size law p q := by
  rw [below_map_iff]
  have e1 : (fun x => enc' (f x)) = enc := funext henc
  have e2 : (fun x => size' (f x)) = size := funext hsize
  rw [e1, e2]

theorem weightedEncoded_filter (enc : α → Option Bytes) :
    ∀ law : Law α, weightedEncoded enc (law.filter fun p => 0 < p.2) = weightedEncoded enc law
  | [] => rfl
  | p :: law => by
    have ih := weightedEncoded_filter enc law
    unfold weightedEncoded at ih ⊢
    by_cases h : 0 < p.2
    · simp [h, ih]
    · have : p.2 = 0 := by omega
      simp [ih, this]

theorem weightedSize_filter (size : α → Nat) :
    ∀ law : Law α, weightedSize size (law.filter fun p => 0 < p.2) = weightedSize size law
  | [] => rfl
  | p :: law => by
    have ih := weightedSize_filter size law
    unfold weightedSize at ih ⊢
    by_cases h : 0 < p.2
    · simp [h, ih]
    · have : p.2 = 0 := by omega
      simp [ih, this]

theorem covers_filter_iff (enc : α → Option Bytes) (law : Law α) :
    Covers enc (law.filter fun p => 0 < p.2) ↔ Covers enc law := by
  unfold Covers
  constructor
  · intro h p hp pos
    exact h p (List.mem_filter.mpr ⟨hp, by simpa using pos⟩) pos
  · intro h p hp pos
    exact h p (List.mem_filter.mp hp).1 pos

theorem below_filter_iff (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p q : Nat) :
    AggregateBelow enc size (law.filter fun p => 0 < p.2) p q ↔ AggregateBelow enc size law p q := by
  unfold AggregateBelow
  rw [covers_filter_iff, weightedEncoded_filter, weightedSize_filter]

theorem covers_total (enc : α → Bytes) (law : Law α) : Covers (fun x => some (enc x)) law :=
  fun _ _ _ => rfl

theorem belowTotal_iff (M : Measured α) (enc : α → Bytes) (p q : Nat) :
    M.BelowTotal enc p q ↔
      0 < q ∧ 0 < weightedSize M.size M.law ∧
        q * weightedEncoded (fun x => some (enc x)) M.law < p * weightedSize M.size M.law :=
  ⟨fun h => h.2, fun h => ⟨covers_total enc M.law, h⟩⟩

theorem within_of_below {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (h : AggregateBelow enc size law p q) : AggregateWithin enc size law p q :=
  ⟨h.1, h.2.1, h.2.2.1, Nat.le_of_lt h.2.2.2⟩

/-- Plaintexts of sizes 1 and 3, each encoded in one byte, with equal weight. -/
def example2 : Law Nat := [(1, 1), (3, 1)]

def oneByte : Nat → Option Bytes := fun _ => some [0]

theorem aggregate_not_pointwise :
    AggregateWithin oneByte id example2 1 2 ∧ ¬ Within id 1 2 [0] 1 := by
  refine ⟨⟨fun _ _ _ => rfl, by decide, by decide, by decide⟩, by unfold Within; decide⟩

theorem aggregate_ne_mean :
    aggregateRatio oneByte id example2 = some (1 / 2) ∧
      ((1 : Rat) / 1 + 1 / 3) / 2 = 2 / 3 ∧ (1 / 2 : Rat) ≠ 2 / 3 := by
  decide +kernel

theorem below_iff_rat {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (covers : Covers enc law) (hq : 0 < q) (hs : 0 < weightedSize size law) :
    AggregateBelow enc size law p q ↔
      (weightedEncoded enc law : Rat) / weightedSize size law < (p : Rat) / q := by
  rw [Ratio.rat_lt_iff hs hq]
  constructor
  · intro h; have := h.2.2.2; rw [Nat.mul_comm]; exact this
  · intro h; exact ⟨covers, hq, hs, by rw [Nat.mul_comm]; exact h⟩

theorem within_iff_rat {enc : α → Option Bytes} {size : α → Nat} {law : Law α} {p q : Nat}
    (covers : Covers enc law) (hq : 0 < q) (hs : 0 < weightedSize size law) :
    AggregateWithin enc size law p q ↔
      (weightedEncoded enc law : Rat) / weightedSize size law ≤ (p : Rat) / q := by
  rw [Ratio.rat_le_iff hs hq]
  constructor
  · intro h; have := h.2.2.2; rw [Nat.mul_comm]; exact this
  · intro h; exact ⟨covers, hq, hs, by rw [Nat.mul_comm]; exact h⟩

theorem q_zero_not_below (enc : α → Option Bytes) (size : α → Nat) (law : Law α) (p : Nat) :
    ¬ AggregateBelow enc size law p 0 := fun h => Nat.lt_irrefl 0 h.2.1

/-- One plaintext of size 1 encoded in 100 bytes. -/
def hundredBytes : Nat → Option Bytes := fun _ => some (List.replicate 100 0)

def single : Law Nat := [(1, 1)]

theorem q_zero_regression :
    0 * weightedEncoded hundredBytes single < 1 * weightedSize id single ∧
      ¬ AggregateBelow hundredBytes id single 1 0 ∧ ¬ AggregateBelow hundredBytes id single 1 1 := by
  refine ⟨by decide, q_zero_not_below _ _ _ _, ?_⟩
  intro h
  have := h.2.2.2
  revert this
  decide

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Aggregate
