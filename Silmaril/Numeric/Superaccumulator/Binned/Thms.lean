module

public import Silmaril.Numeric.Superaccumulator.Binned.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Map
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Grid
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Bounds
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Collect

/-! # Exact refinement and reduction laws for sparse exponent bins -/

public section

namespace Silmaril.Numeric.Superaccumulator.Binned

theorem keys_ordered (a : Acc) : a.keys.Pairwise (· < ·) := by
  simpa only [Nat.compare_eq_lt] using a.ordered_keys

theorem lookup_deposit (a : Acc) (k : Nat) (b : Bin) (i : Nat) :
    (deposit a k b)[i]? = combine a[i]? (if k = i then some b else none) :=
  Proofs.Numeric.Superaccumulator.Binned.lookup_deposit a k b i

/-- Precisely the visited keys are present, including bins whose sum is zero. -/
theorem lookup_reduce (ts : List Term) (i : Nat) :
    let hits := ts.filter (·.index == i)
    (reduce ts)[i]? = if hits = [] then none
      else some ⟨hits.length, (hits.map Term.coeff).sum⟩ :=
  Proofs.Numeric.Superaccumulator.Binned.lookup_reduce ts i

theorem lookup_merge (a b : Acc) (i : Nat) :
    (merge a b)[i]? = combine a[i]? b[i]? :=
  Proofs.Numeric.Superaccumulator.Binned.lookup_merge a b i

theorem merge_empty (a : Acc) : merge a ∅ = a :=
  Proofs.Numeric.Superaccumulator.Binned.merge_empty a

theorem merge_comm (a b : Acc) : merge a b = merge b a :=
  Proofs.Numeric.Superaccumulator.Binned.merge_comm a b

theorem merge_assoc (a b c : Acc) : merge (merge a b) c = merge a (merge b c) :=
  Proofs.Numeric.Superaccumulator.Binned.merge_assoc a b c

theorem reduce_cons (t : Term) (ts : List Term) : reduce (t :: ts) = add (reduce ts) t :=
  Proofs.Numeric.Superaccumulator.Binned.reduce_cons t ts

theorem reduce_append (xs ys : List Term) :
    reduce (xs ++ ys) = merge (reduce xs) (reduce ys) :=
  Proofs.Numeric.Superaccumulator.Binned.reduce_append xs ys

theorem reduce_chunks (chunks : List (List Term)) :
    (chunks.map reduce).foldl merge ∅ = reduce chunks.flatten :=
  Proofs.Numeric.Superaccumulator.Binned.reduce_chunks chunks

/-- Equality of the entire map includes counts and support. -/
theorem reduce_perm {xs ys : List Term} (h : xs.Perm ys) : reduce xs = reduce ys :=
  Proofs.Numeric.Superaccumulator.Binned.reduce_perm h

theorem grid_product (x y : Term) : (x.product y).grid = x.grid * y.grid :=
  Proofs.Numeric.Superaccumulator.Binned.grid_product x y

theorem grid_deposit (a : Acc) (i : Nat) (b : Bin) :
    grid (deposit a i b) = grid a + b.coeff * 2 ^ i :=
  Proofs.Numeric.Superaccumulator.Binned.grid_deposit a i b

theorem grid_add (a : Acc) (t : Term) : grid (add a t) = grid a + t.grid :=
  grid_deposit a t.index ⟨1, t.coeff⟩

theorem grid_merge (a b : Acc) : grid (merge a b) = grid a + grid b :=
  Proofs.Numeric.Superaccumulator.Binned.grid_merge a b

/-- Expansion of shifts may be delayed until after reduction. -/
theorem grid_reduce (ts : List Term) :
    grid (reduce ts) = ts.foldl (fun z t => z + t.grid) 0 :=
  Proofs.Numeric.Superaccumulator.Binned.grid_reduce ts

theorem fits_product {l m p q : Nat} {x y : Term}
    (hx : x.Fits l p) (hy : y.Fits m q) : (x.product y).Fits (l + m) (p + q) :=
  Proofs.Numeric.Superaccumulator.Binned.fits_product hx hy

theorem valid_add {last p : Nat} {a : Acc} {t : Term}
    (ha : Valid last p a) (ht : t.Fits last p) : Valid last p (add a t) :=
  Proofs.Numeric.Superaccumulator.Binned.valid_add ha ht

theorem valid_merge {last p : Nat} {a b : Acc}
    (ha : Valid last p a) (hb : Valid last p b) : Valid last p (merge a b) :=
  Proofs.Numeric.Superaccumulator.Binned.valid_merge ha hb

theorem valid_reduce {last p : Nat} {ts : List Term}
    (h : ∀ t ∈ ts, t.Fits last p) : Valid last p (reduce ts) :=
  Proofs.Numeric.Superaccumulator.Binned.valid_reduce h

theorem count_le_length {ts : List Term} {i : Nat} {b : Bin}
    (h : (reduce ts)[i]? = some b) : b.count ≤ ts.length :=
  Proofs.Numeric.Superaccumulator.Binned.count_le_length h

theorem size_reduce (ts : List Term) : (reduce ts).size ≤ ts.length :=
  Proofs.Numeric.Superaccumulator.Binned.size_reduce ts

theorem size_valid {last p : Nat} {a : Acc} (h : Valid last p a) : a.size ≤ last + 1 :=
  Proofs.Numeric.Superaccumulator.Binned.size_valid h

theorem bin_width {last p g i : Nat} {a : Acc} {b : Bin}
    (h : Valid last p a) (hb : a[i]? = some b) (hc : b.count ≤ 2 ^ g) :
    b.coeff.natAbs < 2 ^ (p + g) :=
  Proofs.Numeric.Superaccumulator.Binned.bin_width h hb hc

/-- A sufficient signed width for this bin, including the sign bit. -/
theorem bin_roundtrip {last p g i : Nat} {a : Acc} {b : Bin}
    (h : Valid last p a) (hb : a[i]? = some b) (hc : b.count ≤ 2 ^ g) :
    (BitVec.ofInt (p + g + 1) b.coeff).toInt = b.coeff :=
  Proofs.Numeric.Superaccumulator.Binned.bin_roundtrip h hb hc

variable {α : Type} (f : α → Option Term)

theorem collect_eq (xs : List α) : collect? f xs = (xs.mapM f).map reduce :=
  Proofs.Numeric.Superaccumulator.Binned.collect_eq f xs

theorem collect_grid (xs : List α) :
    (collect? f xs).map grid =
      xs.foldlM (fun z x => (f x).map (fun t => z + t.grid)) 0 :=
  Proofs.Numeric.Superaccumulator.Binned.collect_grid f xs

theorem collect_append (xs ys : List α) :
    collect? f (xs ++ ys) = (collect? f xs).bind (fun a => (collect? f ys).map (merge a)) :=
  Proofs.Numeric.Superaccumulator.Binned.collect_append f xs ys

theorem collect_perm {xs ys : List α} (h : xs.Perm ys) : collect? f xs = collect? f ys :=
  Proofs.Numeric.Superaccumulator.Binned.collect_perm f h

theorem collect_bounds {last p : Nat} (hf : ∀ x t, f x = some t → t.Fits last p)
    {xs : List α} {a : Acc} (h : collect? f xs = some a) :
    Valid last p a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length :=
  Proofs.Numeric.Superaccumulator.Binned.collect_bounds f hf h

end Silmaril.Numeric.Superaccumulator.Binned
