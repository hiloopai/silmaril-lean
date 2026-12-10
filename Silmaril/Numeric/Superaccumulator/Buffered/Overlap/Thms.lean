module

public import Silmaril.Numeric.Superaccumulator.Buffered.Overlap.Defs
public import Silmaril.Numeric.Superaccumulator.Overlap.Transfer.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Transfer
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Accounting
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Stream
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Overlap.Reduction

/-! # Correctness and capacity of two-level binary64 sums -/

public section

namespace Silmaril.Numeric.Superaccumulator.Buffered.Overlap

open Ieee754 (Binary Binary64 RoundingMode)
open Silmaril.Numeric.Superaccumulator.Overlap

variable {i f : ℕ} {b : Batch} {s : Block}

/-! ## One batch, three consecutive chunks -/

theorem deposit3_local (pre post : List ℤ) (x y z l m h : ℤ) :
    deposit3 (pre ++ x :: y :: z :: post) pre.length l m h =
      pre ++ (x + l) :: (y + m) :: (z + h) :: post := by
  induction pre <;> simp_all [deposit3]

theorem limbs_exact (hb : b.Rep i f) :
    let t := b.limbs i (keyShift i % 32)
    let sign := signed (negative i)
    radix ^ (keyShift i / 32) * (sign t.lo + radix * (sign t.mid + radix * sign t.hi)) =
      b.grid i :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.limbs_exact hb

/-- Masked extraction preserves the entire block defined by the generic limb split. -/
theorem transfer_eq_limbs (s : Block) (hb : b.Rep i f) :
    let t := b.limbs i (keyShift i % 32)
    let sign := signed (negative i)
    transfer s i b =
      ⟨deposit3 (prepare s).chunks (keyShift i / 32) (sign t.lo) (sign t.mid) (sign t.hi),
       s.count + b.used, (prepare s).pending + 1⟩ := by
  unfold transfer
  rw [Transfer.digits_eq hb (Nat.mod_lt _ (by decide : 0 < 32))]

/-- Exact agreement with the packed transfer on live batches, before normalization. -/
theorem packed_transfer_eq {a : Packed.Acc} (ha : Valid a.block)
    (he : exponent i ≠ 2047) (hn : b.used ≠ 0) :
    Transfer.transfer a i b = ⟨transfer a.block i b, a.summary.merge (.finite (negative i))⟩ :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.packed_transfer_eq ha he hn

theorem batch_bound (hb : b.Rep i f) (he : exponent i ≠ 2047) :
    within (b.grid i) (b.used * maxTerm) :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.batch_bound hb he

theorem transfer_spec (hs : Valid s) (hb : b.Rep i f) (he : exponent i ≠ 2047)
    (hc : s.count + b.used ≤ capacity) :
    Valid (transfer s i b) ∧ value (transfer s i b).chunks = value s.chunks + b.grid i :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.transfer_spec hs hb he hc

/-- The pending counter measures transfers. The capacity counter measures inputs. -/
theorem transfer_counts (s : Block) (i : ℕ) (b : Batch) :
    (transfer s i b).count = s.count + b.used ∧
      (transfer s i b).pending = if s.pending = budget then 1 else s.pending + 1 := by
  simp only [transfer, prepare]
  split <;> simp [normalize]

theorem transfer_safe (hs : Valid s) (hb : b.Rep i f) (he : exponent i ≠ 2047)
    (hc : s.count + b.used ≤ capacity) :
    (∀ c ∈ (transfer s i b).chunks, fits64 c) ∧ sweepSafe (transfer s i b).chunks 0 :=
  valid_safe (transfer_spec hs hb he hc).1

/-! ## Streaming and final drain -/

theorem initial_valid : ({} : Buffer).Valid :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.initial_valid

theorem add_spec {a : Buffer} (ha : a.Valid) (hc : a.count < capacity) (x : Binary64) :
    (a.add x).Valid ∧ (a.add x).project = a.project.add x :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.add_spec ha hc x

theorem flush_spec {a : Buffer} (ha : a.Valid) (i : ℕ) :
    (a.flush i).Valid ∧ (a.flush i).project.drain = a.project.drain :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.flush_spec ha i

theorem fold_spec (xs : List Binary64) {a : Buffer} (ha : a.Valid)
    (hc : a.count + xs.length ≤ capacity) :
    let b := xs.foldl Buffer.add a
    b.Valid ∧ b.project.drain = a.project.drain.merge (sumState xs) :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.fold_spec xs ha hc

theorem settle_spec {a : Buffer} (ha : a.Valid) :
    Valid a.settle.block ∧ a.settle.read = a.project.drain :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.settle_spec ha

theorem settled_count {a : Buffer} (ha : a.Valid) : a.settle.block.count = a.count :=
  congrArg State.count (settle_spec ha).2

/-- Independent streams can be joined chunkwise after all live batches transfer. -/
theorem join_settled {a b : Buffer} (ha : a.Valid) (hb : b.Valid)
    (hc : a.count + b.count ≤ capacity) :
    ∃ c, a.settle.join? b.settle = some c ∧ Valid c.block ∧
      c.read = a.settle.read.merge b.settle.read :=
  Packed.join_spec (settle_spec ha).1 (settle_spec hb).1
    (by rwa [settled_count ha, settled_count hb])

theorem extend_spec {a : Buffer} (ha : a.Valid) (xs : List Binary64)
    (hc : a.count + xs.length ≤ capacity) :
    ∃ b, a.extend? xs = some b ∧ b.Valid ∧
      b.settle.read = a.settle.read.merge (sumState xs) := by
  obtain ⟨hv, he⟩ := fold_spec xs ha hc
  refine ⟨_, ite_eq_left hc, hv, ?_⟩
  rw [(settle_spec hv).2, (settle_spec ha).2, he]

theorem extend_reject (a : Buffer) (xs : List Binary64) :
    a.extend? xs = none ↔ capacity < a.count + xs.length := by
  simp [Buffer.extend?]

/-! ## Admitted trees and permutations, including capacity rejection -/

theorem sum_spec (xs : List Binary64) (hc : xs.length ≤ capacity) :
    ∃ a, sum? xs = some a ∧ Valid a.block ∧ a.read = sumState xs :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.sum_spec xs hc

theorem tree_spec (t : Packed.Tree) (hc : t.terms.length ≤ capacity) :
    ∃ a, run? t = some a ∧ Valid a.block ∧ a.read = sumState t.terms :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.tree_spec t hc

theorem tree_reject (t : Packed.Tree) (hc : capacity < t.terms.length) : run? t = none :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.tree_reject t hc

theorem tree_perm {s t : Packed.Tree} (h : s.terms.Perm t.terms) :
    (run? s).map Packed.Acc.read = (run? t).map Packed.Acc.read ∧
      (run? s).map (fun a => normalize a.block) = (run? t).map (fun a => normalize a.block) :=
  Proofs.Numeric.Superaccumulator.Buffered.Overlap.tree_perm h

/-- Complete packed result, including all flags and the special-value policy. -/
theorem tree_finish (mode : RoundingMode) (t : Packed.Tree) (hc : t.terms.length ≤ capacity) :
    (run? t).map (fun a => a.read.finish mode) =
      some (Binary.deliver .binary64 mode (reference mode (t.terms.map scalarSpec))) := by
  obtain ⟨a, e, _, h⟩ := tree_spec t hc
  rw [e, Option.map_some, h, ← Superaccumulator.sumWith_eq]
  rfl

theorem sumWith_eq (mode : RoundingMode) (xs : List Binary64) (hc : xs.length ≤ capacity) :
    sumWith? mode xs = some (Binary.deliver .binary64 mode (reference mode (xs.map scalarSpec))) :=
  tree_finish mode (.batch xs) hc

/-- Both the dense-sink and small-only APIs agree on admitted inputs. -/
theorem sumWith_agrees (mode : RoundingMode) (xs : List Binary64) (hc : xs.length ≤ capacity) :
    sumWith? mode xs = some (Buffered.sumWith mode xs) ∧
      sumWith? mode xs = Packed.sumWith? mode xs := by
  rw [sumWith_eq mode xs hc, Buffered.sumWith_eq, Packed.sumWith_eq mode xs hc,
    Superaccumulator.sumWith_eq]
  exact ⟨rfl, rfl⟩

theorem sumWith_reject (mode : RoundingMode) (xs : List Binary64) :
    sumWith? mode xs = none ↔ capacity < xs.length := by
  simp [sumWith?, sum?, Buffer.extend?]

theorem sumWith_spec (mode : RoundingMode) (xs : List Binary64) (hc : xs.length ≤ capacity) :
    ∃ r, sumWith? mode xs = some r ∧
      Ieee754.Std.Deliver Ieee754.Std.Interchange.binary64.fmt .afterRounding mode
        (reference mode (xs.map scalarSpec)) r.value.datum r.flags :=
  ⟨_, sumWith_eq mode xs hc, Binary.deliver_spec mode _⟩

end Silmaril.Numeric.Superaccumulator.Buffered.Overlap
