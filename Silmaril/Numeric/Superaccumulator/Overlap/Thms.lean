module

public import Silmaril.Numeric.Superaccumulator.Overlap.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Split
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Chunks
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Blocks
import Silmaril.Proofs.Numeric.Superaccumulator.Overlap.Reduction

/-! # Finite binary64 alignment, signed word safety and reproducible reductions -/

public section

namespace Silmaril.Numeric.Superaccumulator.Overlap

/-- Bounds on the index and unsigned intermediates before sign application. -/
theorem split_bounds (x : Finite64) :
    x.index < 64 ∧ x.mantissa < 2 ^ 53 ∧
    2 ≤ x.cut ∧ x.cut ≤ 2 ^ 32 ∧ x.scale ≤ 2 ^ 31 ∧
    x.mantissa % x.cut * x.scale < 2 ^ 32 ∧ x.mantissa / x.cut < 2 ^ 52 :=
  Proofs.Numeric.Superaccumulator.Overlap.split_bounds x

theorem deltas (x : Finite64) :
    within x.low (radix - 1) ∧ within x.high (2 ^ 52 - 1) :=
  Proofs.Numeric.Superaccumulator.Overlap.deltas x

theorem split_exact (x : Finite64) :
    radix ^ x.index * (x.low + radix * x.high) = x.units :=
  Proofs.Numeric.Superaccumulator.Overlap.split_exact x

theorem term_bound (x : Finite64) : within x.units maxTerm :=
  Proofs.Numeric.Superaccumulator.Overlap.term_bound x

/-- Only the indicated adjacent pair changes. -/
theorem deposit_pair (pre post : List Int) (a b l h : Int) :
    deposit (pre ++ a :: b :: post) pre.length l h = pre ++ (a + l) :: (b + h) :: post := by
  induction pre <;> simp_all [deposit]

theorem deposit_value (cs : List Int) (i : Nat) (l h : Int) (hi : i + 1 < cs.length) :
    value (deposit cs i l h) = value cs + radix ^ i * (l + radix * h) :=
  Proofs.Numeric.Superaccumulator.Overlap.deposit_value cs i l h hi

/-- The addition fits even with an incoming carry of either sign at the budget ceiling. -/
theorem carry_step {p : Nat} {c k : Int}
    (hp : p ≤ budget) (hc : within c (room p)) (hk : within k (2 ^ 31)) :
    fits64 k ∧ fits64 (c + k) ∧ within ((c + k) / radix) (2 ^ 31) :=
  Proofs.Numeric.Superaccumulator.Overlap.carry_step hp hc hk

theorem sweep_value (cs : List Int) (k : Int) (hne : cs ≠ []) :
    value (sweep cs k) = value cs + k :=
  Proofs.Numeric.Superaccumulator.Overlap.sweep_value cs k hne

theorem sweep_normal (cs : List Int) (k : Int)
    (hl : -(radix ^ cs.length) ≤ value cs + k) (hu : value cs + k < radix ^ cs.length) :
    normal (sweep cs k) :=
  Proofs.Numeric.Superaccumulator.Overlap.sweep_normal cs k hl hu

theorem normal_unique {xs ys : List Int} (hx : normal xs) (hy : normal ys)
    (hl : xs.length = ys.length) (hv : value xs = value ys) : xs = ys :=
  Proofs.Numeric.Superaccumulator.Overlap.normal_unique hx hy hl hv

theorem capacity_bound : (capacity : Int) * maxTerm < radix ^ width :=
  Proofs.Numeric.Superaccumulator.Overlap.capacity_bound

theorem empty_valid : Valid empty :=
  Proofs.Numeric.Superaccumulator.Overlap.empty_valid

/-- Covers all stored digits and every carry addition, including the signed top. -/
theorem valid_safe {b : Block} (hb : Valid b) :
    (∀ c ∈ b.chunks, fits64 c) ∧ sweepSafe b.chunks 0 :=
  Proofs.Numeric.Superaccumulator.Overlap.valid_safe hb

/-- Lossless signed 64-bit storage of any proven-safe temporary or digit. -/
theorem word_exact {x : Int} (hx : fits64 x) : (BitVec.ofInt 64 x).toInt = x :=
  BitVec.toInt_ofInt_eq_self (by decide) hx.1 hx.2

theorem normalize_spec {b : Block} (hb : Valid b) :
    Valid (normalize b) ∧ normal (normalize b).chunks ∧
    value (normalize b).chunks = value b.chunks :=
  Proofs.Numeric.Superaccumulator.Overlap.normalize_spec hb

/-- At a given count, normalization depends only on the exact integer. -/
theorem normalize_eq {a b : Block} (ha : Valid a) (hb : Valid b)
    (hc : a.count = b.count) (hv : value a.chunks = value b.chunks) :
    normalize a = normalize b :=
  Proofs.Numeric.Superaccumulator.Overlap.normalize_eq ha hb hc hv

/-- The two addition results are stored unchanged in the valid output. -/
theorem push_spec {b : Block} (hb : Valid b) (hc : b.count < capacity) (x : Finite64) :
    Valid (push b x) ∧ value (push b x).chunks = value b.chunks + x.units :=
  Proofs.Numeric.Superaccumulator.Overlap.push_spec hb hc x

/-- Applies also to every prefix of an admitted batch. -/
theorem fold_spec (xs : List Finite64) {b : Block} (hb : Valid b)
    (hc : b.count + xs.length ≤ capacity) :
    Valid (xs.foldl push b) ∧ (xs.foldl push b).count = b.count + xs.length ∧
    value (xs.foldl push b).chunks = value b.chunks + (xs.map Finite64.units).sum :=
  Proofs.Numeric.Superaccumulator.Overlap.fold_spec xs hb hc

theorem accumulate_spec (xs : List Finite64) {b : Block} (hb : Valid b)
    (hc : b.count + xs.length ≤ capacity) :
    ∃ c, accumulate? b xs = some c ∧ Valid c ∧ c.count = b.count + xs.length ∧
      value c.chunks = value b.chunks + (xs.map Finite64.units).sum :=
  Proofs.Numeric.Superaccumulator.Overlap.accumulate_spec xs hb hc

/-- Full equality after normalization, including simultaneous capacity rejection. -/
theorem accumulate_perm {xs ys : List Finite64} (h : xs.Perm ys) {b : Block} (hb : Valid b) :
    (accumulate? b xs).map normalize = (accumulate? b ys).map normalize :=
  Proofs.Numeric.Superaccumulator.Overlap.accumulate_perm h hb

/-- The intermediate pairwise sums and the final carry pass are bounded. -/
theorem combined_spec {a b : Block} (ha : Valid a) (hb : Valid b) :
    (combined a b).length = width ∧ bounded (combined a b) (radix + radix) ∧
    sweepSafe (combined a b) 0 ∧ value (combined a b) = value a.chunks + value b.chunks :=
  Proofs.Numeric.Superaccumulator.Overlap.combined_spec ha hb

theorem merge_spec {a b : Block} (ha : Valid a) (hb : Valid b)
    (hc : a.count + b.count ≤ capacity) :
    ∃ c, merge? a b = some c ∧ Valid c ∧ c.count = a.count + b.count ∧
      c.pending = 0 ∧ normal c.chunks ∧ value c.chunks = value a.chunks + value b.chunks :=
  Proofs.Numeric.Superaccumulator.Overlap.merge_spec ha hb hc

theorem accumulate_reject (b : Block) (xs : List Finite64) :
    accumulate? b xs = none ↔ capacity < b.count + xs.length := by
  simp [accumulate?]

theorem merge_reject (a b : Block) : merge? a b = none ↔ capacity < a.count + b.count := by
  simp [merge?]

end Silmaril.Numeric.Superaccumulator.Overlap
