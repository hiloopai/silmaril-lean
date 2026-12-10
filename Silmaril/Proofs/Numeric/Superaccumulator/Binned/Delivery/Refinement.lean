module

public import Silmaril.Numeric.Superaccumulator.Binned.Delivery.Defs
import Silmaril.Numeric.Superaccumulator.Binned.Packed.Thms
import Silmaril.Numeric.Superaccumulator.Thms

/-! Collapse is a homomorphism, including metadata for nonfinite inputs. -/

public section

namespace Silmaril.Proofs.Numeric.Superaccumulator.Binned

open Silmaril.Numeric
open Silmaril.Numeric.Superaccumulator (Kind State scalarTerm dotTerm significand shift)
open Silmaril.Numeric.Superaccumulator.Binned
open Ieee754 Ieee754.Std

variable {F : Interchange} {k : Kind}

theorem unpack_grid (x : Binary F) :
    ((unpack? x).map Term.grid).getD 0 = scalarTerm x := by
  by_cases h : x.fields.exp = F.expMax <;>
    simp [unpack?, Term.grid, scalarTerm, significand, shift, h]

theorem product_grid (x y : Binary F) :
    ((product? x y).map Term.grid).getD 0 = dotTerm x y := by
  rw [Superaccumulator.dotTerm_eq, ← unpack_grid, ← unpack_grid]
  unfold product?
  cases unpack? x <;> cases unpack? y <;> simp [grid_product]

private theorem input_eq (x : Input F k) :
    denseInput F k x =
      ⟨((decompose F k x).map Term.grid).getD 0, 1, summaryOf F k x⟩ := by
  cases k
  · simp [denseInput, decompose, summaryOf, Superaccumulator.ofScalar, unpack_grid]
  · simp [denseInput, decompose, summaryOf, Superaccumulator.ofPair, Superaccumulator.ofProduct,
      product_grid]

theorem push_dense (a : Sparse F k) (x : Input F k) :
    (a.push x).toDense = a.toDense.merge (denseInput F k x) := by
  simp only [input_eq, Sparse.push, Sparse.toDense, State.merge]
  cases decompose F k x <;> simp [grid_add]

theorem merge_dense (a b : Sparse F k) :
    (a.merge b).toDense = a.toDense.merge b.toDense := by
  simp only [Sparse.toDense, Sparse.merge, State.merge, grid_merge]

theorem accumulate_dense (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).toDense = Superaccumulator.reduce (denseInput F k) xs := by
  have aux (a : Sparse F k) : (xs.foldl Sparse.push a).toDense =
      xs.foldl (fun z x => z.merge (denseInput F k x)) a.toDense := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, ih, List.foldl_cons, push_dense]
  exact aux {}

theorem accumulate_capacity (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).count = xs.length ∧ (accumulate F k xs).toDense.Bounded := by
  change (accumulate F k xs).toDense.count = _ ∧ _
  rw [accumulate_dense]
  cases k
  · exact Superaccumulator.sumState_capacity xs
  · exact Superaccumulator.dotState_capacity xs

theorem accumulate_bins (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    (accumulate F k xs).bins = reduce (xs.filterMap (decompose F k)) := by
  have aux (a : Sparse F k) : (xs.foldl Sparse.push a).bins =
      (xs.filterMap (decompose F k)).foldl add a.bins := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons, ih, List.filterMap_cons]
      cases h : decompose F k x <;> simp [Sparse.push, h]
  exact aux {}

private theorem term_fits (x : Input F k) (t : Term) (h : decompose F k x = some t) :
    t.Fits (binLimit F k) (binBits F k) := by
  cases k
  · exact unpack_fits x t h
  · exact product_fits x.1 x.2 t h

theorem accumulate_bounds (F : Interchange) (k : Kind) (xs : List (Input F k)) :
    let a := (accumulate F k xs).bins
    Valid (binLimit F k) (binBits F k) a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length := by
  rw [accumulate_bins]
  have hl := List.length_filterMap_le (decompose F k) xs
  refine ⟨valid_reduce ?_, (size_reduce _).trans hl, fun _ _ h => (count_le_length h).trans hl⟩
  intro t ht
  obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp ht
  exact term_fits x t hx

theorem accumulate_finite {xs : List (Input F k)} {a : Acc}
    (h : collect? (decompose F k) xs = some a) : (accumulate F k xs).bins = a := by
  have aux (ys : List (Input F k)) (ts : List Term) (he : ys.mapM (decompose F k) = some ts) :
      ys.filterMap (decompose F k) = ts := by
    induction ys generalizing ts with
    | nil => simpa using he
    | cons x ys ih =>
      rw [List.mapM_cons] at he
      cases hx : decompose F k x <;> cases hy : ys.mapM (decompose F k) <;> simp [hx, hy] at he
      simp [hx, ih _ hy, ← he]
  rw [collect_eq] at h
  obtain ⟨ts, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [accumulate_bins, aux xs ts ht]

/-- A dense observation alone does not identify the bins. -/
private theorem sparse_ext {a b : Sparse F k} (hb : a.bins = b.bins)
    (hd : a.toDense = b.toDense) : a = b := by
  cases a
  cases b
  simp only [Sparse.toDense, State.mk.injEq] at hd
  simp only [Sparse.mk.injEq]
  exact ⟨hb, hd.2⟩

theorem sparse_assoc (a b c : Sparse F k) : (a.merge b).merge c = a.merge (b.merge c) := by
  apply sparse_ext
  · exact merge_assoc _ _ _
  · simp only [merge_dense, Superaccumulator.merge_assoc]

theorem sparse_comm (a b : Sparse F k) : a.merge b = b.merge a := by
  apply sparse_ext
  · exact merge_comm _ _
  · rw [merge_dense, merge_dense, Superaccumulator.merge_comm]

theorem sparse_empty (a : Sparse F k) : a.merge {} = a := by
  apply sparse_ext
  · exact merge_empty _
  · rw [merge_dense]
    exact Superaccumulator.merge_empty _

theorem accumulate_append (F : Interchange) (k : Kind) (xs ys : List (Input F k)) :
    accumulate F k (xs ++ ys) = (accumulate F k xs).merge (accumulate F k ys) := by
  apply sparse_ext
  · simp only [Sparse.merge, accumulate_bins, List.filterMap_append, reduce_append]
  · simp only [merge_dense, accumulate_dense, Superaccumulator.reduce_append]

theorem accumulate_perm {xs ys : List (Input F k)} (h : xs.Perm ys) :
    accumulate F k xs = accumulate F k ys := by
  apply sparse_ext
  · rw [accumulate_bins, accumulate_bins]
    exact reduce_perm (h.filterMap _)
  · rw [accumulate_dense, accumulate_dense]
    exact Superaccumulator.reduce_perm _ h

end Silmaril.Proofs.Numeric.Superaccumulator.Binned
