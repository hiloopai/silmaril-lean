module

public import Silmaril.Numeric.Superaccumulator.Binned.Delivery.Defs
public import Silmaril.Numeric.Superaccumulator.Binned.Packed.Thms
public import Silmaril.Numeric.Superaccumulator.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Delivery.Refinement

/-! # Refinement of the dense IEEE reduction, including all flags -/

public section

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754 Ieee754.Std

variable {F : Interchange} {k : Kind}

theorem unpack_grid (x : Binary F) :
    ((unpack? x).map Term.grid).getD 0 = scalarTerm x :=
  Proofs.Numeric.Superaccumulator.Binned.unpack_grid x

theorem product_grid (x y : Binary F) :
    ((product? x y).map Term.grid).getD 0 = dotTerm x y :=
  Proofs.Numeric.Superaccumulator.Binned.product_grid x y

theorem push_dense (a : Sparse F k) (x : Input F k) :
    (a.push x).toDense = a.toDense.merge (denseInput F k x) :=
  Proofs.Numeric.Superaccumulator.Binned.push_dense a x

theorem merge_dense (a b : Sparse F k) :
    (a.merge b).toDense = a.toDense.merge b.toDense :=
  Proofs.Numeric.Superaccumulator.Binned.merge_dense a b

/-- Equality includes the signed grid total, global count and all presence bits. -/
theorem accumulate_dense (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).toDense = Superaccumulator.reduce (denseInput F k) xs :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_dense F k xs

/-- Any permitted dense parallel reduction gives the same observation. -/
theorem accumulate_reduction {xs : List (Input F k)} {s : State F k}
    (h : Reduction (denseInput F k) xs s) : (accumulate F k xs).toDense = s :=
  (accumulate_dense F k xs).trans (Superaccumulator.reduction_eq h).symm

theorem accumulate_bins (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).bins = reduce (xs.filterMap (decompose F k)) :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_bins F k xs

/-- Agreement with the rejecting API whenever it succeeds. -/
theorem accumulate_finite {xs : List (Input F k)} {a : Acc}
    (h : collect? (decompose F k) xs = some a) : (accumulate F k xs).bins = a :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_finite h

theorem accumulate_bounds (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    let a := (accumulate F k xs).bins
    Valid (binLimit F k) (binBits F k) a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_bounds F k xs

/-- Widths chosen from the input length suffice at every occupied key, even with specials. -/
theorem accumulate_bin_capacity (F : Interchange) (k : Kind) (xs : List (Input F k))
    {i : Nat} {b : Bin} (hb : (accumulate F k xs).bins[i]? = some b) :
    (BitVec.ofInt (binBits F k + Nat.clog 2 xs.length + 1) b.coeff).toInt = b.coeff ∧
      (BitVec.ofNat (Nat.clog 2 (xs.length + 1)) b.count).toNat = b.count := by
  obtain ⟨hv, _, hc⟩ := accumulate_bounds F k xs
  exact bin_capacity hv hb (hc i b hb)

theorem accumulate_capacity (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).count = xs.length ∧ (accumulate F k xs).toDense.Bounded :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_capacity F k xs

/-- The dense width suffices when expanding a sparse state at the end. -/
theorem accumulate_word (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    let z := grid (accumulate F k xs).bins
    (BitVec.ofInt (width F k xs.length) z).toInt = z :=
  word_exact (accumulate_capacity F k xs).2 (accumulate_capacity F k xs).1.le

theorem sparse_assoc (a b c : Sparse F k) : (a.merge b).merge c = a.merge (b.merge c) :=
  Proofs.Numeric.Superaccumulator.Binned.sparse_assoc a b c

theorem sparse_comm (a b : Sparse F k) : a.merge b = b.merge a :=
  Proofs.Numeric.Superaccumulator.Binned.sparse_comm a b

theorem sparse_empty (a : Sparse F k) : a.merge {} = a :=
  Proofs.Numeric.Superaccumulator.Binned.sparse_empty a

theorem accumulate_append (F : Interchange) (k : Kind) (xs ys : List (Input F k)) :
    accumulate F k (xs ++ ys) = (accumulate F k xs).merge (accumulate F k ys) :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_append F k xs ys

theorem accumulate_perm {xs ys : List (Input F k)} (h : xs.Perm ys) :
    accumulate F k xs = accumulate F k ys :=
  Proofs.Numeric.Superaccumulator.Binned.accumulate_perm h

/-- Agreement of the entire packed result and flags in every rounding direction. -/
theorem sumWith_dense (mode : RoundingMode) (xs : List (Binary F)) :
    sumWith mode xs = Superaccumulator.sumWith mode xs := by
  unfold sumWith Sparse.finish
  rw [accumulate_dense]
  rfl

theorem dotWith_dense (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    dotWith mode xs = Superaccumulator.dotWith mode xs := by
  unfold dotWith Sparse.finish
  rw [accumulate_dense]
  rfl

/-- Packed equality with one delivery of the decoded reference, including exceptional outcomes. -/
theorem sumWith_eq (mode : RoundingMode) (xs : List (Binary F)) :
    sumWith mode xs = Binary.deliver F mode (reference mode (xs.map scalarSpec)) :=
  (sumWith_dense mode xs).trans (Superaccumulator.sumWith_eq mode xs)

theorem dotWith_eq (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    dotWith mode xs = Binary.deliver F mode (reference mode (xs.map productSpec)) :=
  (dotWith_dense mode xs).trans (Superaccumulator.dotWith_eq mode xs)

theorem sumWith_spec (mode : RoundingMode) (xs : List (Binary F)) :
    Deliver F.fmt .afterRounding mode (reference mode (xs.map scalarSpec))
      (sumWith mode xs).value.datum (sumWith mode xs).flags := by
  rw [sumWith_dense]
  exact Superaccumulator.sumWith_spec mode xs

theorem dotWith_spec (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    Deliver F.fmt .afterRounding mode (reference mode (xs.map productSpec))
      (dotWith mode xs).value.datum (dotWith mode xs).flags := by
  rw [dotWith_dense]
  exact Superaccumulator.dotWith_spec mode xs

end Silmaril.Numeric.Superaccumulator.Binned
