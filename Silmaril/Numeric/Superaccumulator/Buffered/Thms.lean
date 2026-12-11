module

public import Silmaril.Numeric.Superaccumulator.Buffered.Defs
public import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Batch
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Bins
import Silmaril.Proofs.Numeric.Superaccumulator.Buffered.Stream

/-! # Exact batch transfers and correct rounding of buffered binary64 sums -/

public section

namespace Silmaril.Numeric.Superaccumulator.Buffered

open Ieee754

variable {i f : ℕ} {b : Batch}

/-! ## Keys and modular addition -/

theorem key_lt (x : Binary64) : key x < 4096 :=
  Proofs.Numeric.Superaccumulator.Buffered.key_lt x

theorem fields_eq (x : Binary64) :
    x.fields = ⟨negative (key x), exponent (key x), (raw x).toNat % 2 ^ 52⟩ :=
  Proofs.Numeric.Superaccumulator.Buffered.fields_eq x

theorem raw_eq (x : Binary64) :
    raw x = BitVec.ofNat 64 (key x * 2 ^ 52 + x.fields.frac) :=
  Proofs.Numeric.Superaccumulator.Buffered.raw_eq x

theorem scalarTerm_eq (x : Binary64) :
    scalarTerm x = if exponent (key x) = 2047 then 0
      else align (key x) (x.fields.frac + leading (key x)) :=
  Proofs.Numeric.Superaccumulator.Buffered.scalarTerm_eq x

theorem rep_empty (i : ℕ) : ({} : Batch).Rep i 0 :=
  Proofs.Numeric.Superaccumulator.Buffered.rep_empty i

theorem rep_push (h : b.Rep i f) (hc : b.used < limit) (x : Binary64) (hk : key x = i) :
    (b.push x).Rep i (f + x.fields.frac) :=
  Proofs.Numeric.Superaccumulator.Buffered.rep_push h hc x hk

theorem batch_spec (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hc : xs.length ≤ limit) :
    let v := xs.foldl Batch.push {}
    v.used = xs.length ∧ v.Rep i (xs.map (fun x => x.fields.frac)).sum :=
  Proofs.Numeric.Superaccumulator.Buffered.batch_spec xs hk hc

theorem fractions_eq (h : b.Rep i f) : b.fractions i = f :=
  Proofs.Numeric.Superaccumulator.Buffered.fractions_eq h

/-- At capacity all the metadata has already wrapped away. -/
theorem full_fractions (h : b.Rep i f) (hc : b.used = limit) : b.word.toNat = f := by
  simpa [Batch.fractions, hc] using fractions_eq h

/-- Works at every count up to 4096. Exponent zero needs no leading bits. -/
theorem coefficient_eq (h : b.Rep i f) :
    b.coefficient i = f + b.used * leading i := by
  rw [Batch.coefficient, fractions_eq h]

theorem batch_coefficient (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hc : xs.length ≤ limit) :
    (xs.foldl Batch.push {}).coefficient i =
      (xs.map (fun x => x.fields.frac)).sum + xs.length * leading i := by
  obtain ⟨hn, hv⟩ := batch_spec xs hk hc
  rw [coefficient_eq hv, hn]

theorem coefficient_le (h : b.Rep i f) :
    b.coefficient i ≤ b.used * (2 ^ 52 - 1 + leading i) :=
  Proofs.Numeric.Superaccumulator.Buffered.coefficient_le h

theorem coefficient_lt (h : b.Rep i f) :
    b.coefficient i < if exponent i = 0 then 2 ^ 64 else 2 ^ 65 :=
  Proofs.Numeric.Superaccumulator.Buffered.coefficient_lt h

/-! ## Sink interface. The sign is separate from the unsigned limbs. -/

theorem limbs_spec (h : b.Rep i f) {offset : ℕ} (ho : offset < 32) :
    let t := b.limbs i offset
    t.lo < 2 ^ 32 ∧ t.mid < 2 ^ 32 ∧ t.hi < 2 ^ 32 ∧
      t.lo + t.mid * 2 ^ 32 + t.hi * 2 ^ 64 = b.coefficient i * 2 ^ offset :=
  Proofs.Numeric.Superaccumulator.Buffered.limbs_spec h ho

theorem limbs_place (h : b.Rep i f) (s : ℕ) :
    let t := b.limbs i (s % 32)
    (t.lo + t.mid * 2 ^ 32 + t.hi * 2 ^ 64) * 2 ^ (32 * (s / 32)) =
      b.coefficient i * 2 ^ s :=
  Proofs.Numeric.Superaccumulator.Buffered.limbs_place h s

/-- Both the least-quantum grid and Neal's one-bit-finer grid place
the first limb at index at most 63. -/
theorem keyShift_le (he : exponent i ≠ 2047) :
    keyShift i ≤ 2045 ∧ (keyShift i + 1) / 32 ≤ 63 := by
  unfold keyShift exponent
  unfold exponent at he
  omega

theorem grid_empty (i : ℕ) : ({} : Batch).grid i = 0 :=
  Proofs.Numeric.Superaccumulator.Buffered.grid_empty i

theorem grid_push (h : b.Rep i f) (hc : b.used < limit) (x : Binary64)
    (hk : key x = i) (he : exponent i ≠ 2047) :
    (b.push x).grid i = b.grid i + scalarTerm x :=
  Proofs.Numeric.Superaccumulator.Buffered.grid_push h hc x hk he

theorem batch_grid (xs : List Binary64) (hk : ∀ x ∈ xs, key x = i)
    (hc : xs.length ≤ limit) (he : exponent i ≠ 2047) :
    (xs.foldl Batch.push {}).grid i = (xs.map scalarTerm).sum :=
  Proofs.Numeric.Superaccumulator.Buffered.batch_grid xs hk hc he

theorem next_spec (h : b.Rep i f) (x : Binary64) (hk : key x = i) (he : exponent i ≠ 2047) :
    let p := b.next i x
    (0 < p.1.used ∧ ∃ g, p.1.Rep i g) ∧ p.2 + p.1.grid i = b.grid i + scalarTerm x :=
  Proofs.Numeric.Superaccumulator.Buffered.next_spec h x hk he

/-! ## Streaming, arbitrary early flushes, grouping and order -/

theorem size_le {a : Acc} (h : a.Valid) : a.bins.size ≤ 4094 :=
  Proofs.Numeric.Superaccumulator.Buffered.size_le h

theorem add_spec {a : Acc} (h : a.Valid) (x : Binary64) :
    (a.add x).Valid ∧ (a.add x).drain = a.drain.merge (ofScalar x) :=
  Proofs.Numeric.Superaccumulator.Buffered.add_spec h x

theorem flush_spec (a : Acc) (i : ℕ) : (a.flush i).drain = a.drain :=
  Proofs.Numeric.Superaccumulator.Buffered.flush_spec a i

theorem valid_flush {a : Acc} (h : a.Valid) (i : ℕ) : (a.flush i).Valid :=
  Proofs.Numeric.Superaccumulator.Buffered.valid_flush h i

theorem merge_spec (a b : Acc) : (a.merge b).drain = a.drain.merge b.drain :=
  Proofs.Numeric.Superaccumulator.Buffered.merge_spec a b

theorem collect_run (xs : List Binary64) : Run xs (collect xs) :=
  Proofs.Numeric.Superaccumulator.Buffered.collect_run xs

theorem run_spec {xs : List Binary64} {a : Acc} (h : Run xs a) :
    a.Valid ∧ a.drain = sumState xs :=
  Proofs.Numeric.Superaccumulator.Buffered.run_spec h

theorem collect_spec (xs : List Binary64) :
    (collect xs).Valid ∧ (collect xs).drain = sumState xs :=
  run_spec (collect_run xs)

theorem run_capacity {xs : List Binary64} {a : Acc} (h : Run xs a) :
    a.count = xs.length ∧ a.drain.Bounded := by
  change a.drain.count = _ ∧ _
  rw [(run_spec h).2]
  exact sumState_capacity xs

/-- Any run gives the reference word and flags, including at exceptional inputs. -/
theorem run_finish {xs : List Binary64} {a : Acc} (h : Run xs a) (mode : RoundingMode) :
    a.drain.finish mode = Binary.deliver .binary64 mode (reference mode (xs.map scalarSpec)) := by
  rw [(run_spec h).2]
  exact Superaccumulator.sumWith_eq mode xs

theorem sumWith_eq (mode : RoundingMode) (xs : List Binary64) :
    sumWith mode xs = Binary.deliver .binary64 mode (reference mode (xs.map scalarSpec)) :=
  run_finish (collect_run xs) mode

theorem sumWith_spec (mode : RoundingMode) (xs : List Binary64) :
    Std.Deliver Std.Interchange.binary64.fmt .afterRounding mode
      (reference mode (xs.map scalarSpec)) (sumWith mode xs).value.datum (sumWith mode xs).flags := by
  rw [sumWith_eq]
  exact Binary.deliver_spec mode _

theorem sumWith_perm (mode : RoundingMode) {xs ys : List Binary64} (h : xs.Perm ys) :
    sumWith mode xs = sumWith mode ys := by
  unfold sumWith
  rw [(run_spec (.perm (collect_run xs) h)).2, (collect_spec ys).2]

end Silmaril.Numeric.Superaccumulator.Buffered
