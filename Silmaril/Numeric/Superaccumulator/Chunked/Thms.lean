module

public import Silmaril.Numeric.Superaccumulator.Chunked.Defs
import Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Limbs
import Silmaril.Proofs.Numeric.Superaccumulator.Chunked.Reduction

/-! Signed-grid refinement, finite capacity and reproducibility for normalized limb blocks. -/

public section

namespace Silmaril.Numeric.Superaccumulator.Chunked

variable {w n : Nat}

theorem base_pos (w : Nat) : 0 < base w :=
  Proofs.Numeric.Superaccumulator.Chunked.base_pos w

/-- Euclidean splitting is exact even for a negative coefficient. -/
theorem carry_spec (w : Nat) (t : Int) :
    (BitVec.ofInt w t).toNat + base w * (t / base w) = t :=
  Proofs.Numeric.Superaccumulator.Chunked.carry_spec w t

/-- The unsigned temporary needs at most one extra bit. The outgoing carry is again a bit. -/
theorem carry_bound (a b : BitVec w) (c : Int) (hc : 0 ≤ c ∧ c ≤ 1) :
    let t := (a.toNat : Int) + b.toNat + c
    0 ≤ t ∧ t < 2 * base w ∧ 0 ≤ t / base w ∧ t / base w ≤ 1 :=
  Proofs.Numeric.Superaccumulator.Chunked.carry_bound a b c hc

/-- Bounds the digit addition only. The remaining signed input quotient is unrestricted. -/
theorem insert_carry_bound (a : BitVec w) (z : Int) :
    let t := a.toNat + z % base w
    0 ≤ t ∧ t < 2 * base w ∧ 0 ≤ t / base w ∧ t / base w ≤ 1 :=
  Proofs.Numeric.Superaccumulator.Chunked.insert_carry_bound a z

/-- The inclusive input bound shrinks by one limb at each step. The upper endpoint allows a carry. -/
theorem insert_step_bound (a : BitVec w) (z : Int)
    (hz : -limit w (n + 1) ≤ z ∧ z ≤ limit w (n + 1)) :
    let next := z / base w + (a.toNat + z % base w) / base w
    (-limit w n) ≤ next ∧ next ≤ limit w n :=
  Proofs.Numeric.Superaccumulator.Chunked.insert_step_bound a z hz

/-- At the final insertion step this inclusive bound suffices for one extra signed bit. -/
theorem top_insert_bound (hw : 0 < w) (a : BitVec w) (z : Int)
    (hz : -limit w 0 ≤ z ∧ z ≤ limit w 0) :
    -base w ≤ a.toInt + z ∧ a.toInt + z < base w :=
  Proofs.Numeric.Superaccumulator.Chunked.top_insert_bound hw a z hz

/-- One extra signed bit suffices for the high-word merge, even on overflow. -/
theorem top_merge_bound (hw : 0 < w) (a b : BitVec w) (c : Int) (hc : 0 ≤ c ∧ c ≤ 1) :
    let t := a.toInt + b.toInt + c
    (-base w) ≤ t ∧ t < base w :=
  Proofs.Numeric.Superaccumulator.Chunked.top_merge_bound hw a b c hc

theorem value_fits (x : State w n) : Fits w n (value x) :=
  Proofs.Numeric.Superaccumulator.Chunked.value_fits x

theorem value_zero (w n : Nat) : value (zero w n) = 0 :=
  Proofs.Numeric.Superaccumulator.Chunked.value_zero w n

theorem negative_spec (x : State w n) : negative x = true ↔ value x < 0 :=
  Proofs.Numeric.Superaccumulator.Chunked.negative_spec x

/-- Equal interpretations imply identical words, including the sign bit. -/
theorem value_inj {x y : State w n} (h : value x = value y) : x = y :=
  Proofs.Numeric.Superaccumulator.Chunked.value_inj h

/-- Both endpoints of the signed interval are sharp. -/
theorem representable_iff (hw : 0 < w) (z : Int) :
    (∃ x : State w n, value x = z) ↔ Fits w n z :=
  Proofs.Numeric.Superaccumulator.Chunked.representable_iff hw z

/-- Only the new subtotal has to fit. The inserted coefficient can be arbitrary. -/
theorem insert_spec (hw : 0 < w) (x : State w n) (z : Int) :
    (insert? x z).map value =
      if Fits w n (value x + z) then some (value x + z) else none :=
  Proofs.Numeric.Superaccumulator.Chunked.insert_spec hw x z

theorem mergeCarry_spec (hw : 0 < w) (x y : State w n) (c : Int) :
    (mergeCarry? x y c).map value =
      if Fits w n (value x + value y + c) then some (value x + value y + c) else none :=
  Proofs.Numeric.Superaccumulator.Chunked.mergeCarry_spec hw x y c

/-- A merge fails exactly when the signed sum is out of range. -/
theorem merge_spec (hw : 0 < w) (x y : State w n) :
    (merge? x y).map value =
      if Fits w n (value x + value y) then some (value x + value y) else none :=
  Proofs.Numeric.Superaccumulator.Chunked.merge_spec hw x y

theorem merge_comm (hw : 0 < w) (x y : State w n) : merge? x y = merge? y x :=
  Proofs.Numeric.Superaccumulator.Chunked.merge_comm hw x y

/-- Exact success criterion from any starting state. -/
theorem fold_spec (hw : 0 < w) (x : State w n) (xs : List Int) (z : Int) :
    (xs.foldlM insert? x).map value = some z ↔
      PrefixesFit w n (value x) xs ∧ value x + xs.sum = z :=
  Proofs.Numeric.Superaccumulator.Chunked.fold_spec hw x xs z

theorem sum_spec (hw : 0 < w) (xs : List Int) (z : Int) :
    (sum? w n xs).map value = some z ↔ PrefixesFit w n 0 xs ∧ xs.sum = z :=
  Proofs.Numeric.Superaccumulator.Chunked.sum_spec hw xs z

/-- Exact success criterion for sequential blocks and binary joins. -/
theorem reduce_spec (hw : 0 < w) (t : Tree) (z : Int) :
    (t.reduce? w n).map value = some z ↔ t.Safe w n ∧ t.terms.sum = z :=
  Proofs.Numeric.Superaccumulator.Chunked.reduce_spec hw t z

/-- Two safe executions with the same multiset give identical states. -/
theorem reduce_eq_of_safe (hw : 0 < w) {a b : Tree} (ha : a.Safe w n) (hb : b.Safe w n)
    (hp : a.terms.Perm b.terms) : a.reduce? w n = b.reduce? w n :=
  Proofs.Numeric.Superaccumulator.Chunked.reduce_eq_of_safe hw ha hb hp

theorem weight_perm {xs ys : List Int} (h : xs.Perm ys) : weight xs = weight ys :=
  Proofs.Numeric.Superaccumulator.Chunked.weight_perm h

/-- A single absolute-sum budget covers every prefix and every join. -/
theorem safe_of_weight (t : Tree) (h : (weight t.terms : Int) < limit w n) : t.Safe w n :=
  Proofs.Numeric.Superaccumulator.Chunked.safe_of_weight t h

/-- Arbitrary reordering, repartitioning and reassociation under one budget. -/
theorem reduce_perm (hw : 0 < w) {a b : Tree} (hp : a.terms.Perm b.terms)
    (h : (weight a.terms : Int) < limit w n) : a.reduce? w n = b.reduce? w n :=
  Proofs.Numeric.Superaccumulator.Chunked.reduce_perm hw hp h

theorem weight_le (xs : List Int) (m : Nat) (h : ∀ x ∈ xs, x.natAbs ≤ m) :
    weight xs ≤ xs.length * m :=
  Proofs.Numeric.Superaccumulator.Chunked.weight_le xs m h

theorem count_budget {xs : List Int} {k m : Nat} (hk : xs.length ≤ k)
    (hm : ∀ x ∈ xs, x.natAbs ≤ m) (h : ((k * m : Nat) : Int) < limit w n) :
    (weight xs : Int) < limit w n :=
  Proofs.Numeric.Superaccumulator.Chunked.count_budget hk hm h

/-- Reserve e bits for the number of terms, p for each magnitude and one for the sign. -/
theorem bit_budget {xs : List Int} {e p : Nat} (hk : xs.length ≤ 2 ^ e)
    (hm : ∀ x ∈ xs, x.natAbs < 2 ^ p) (h : e + p ≤ w * n + (w - 1)) :
    (weight xs : Int) < limit w n :=
  Proofs.Numeric.Superaccumulator.Chunked.bit_budget hk hm h

theorem reduce_exact (hw : 0 < w) (t : Tree) (h : (weight t.terms : Int) < limit w n) :
    (t.reduce? w n).map value = some t.terms.sum :=
  (reduce_spec hw t _).mpr ⟨safe_of_weight t h, rfl⟩

theorem sum_exact (hw : 0 < w) (xs : List Int) (h : (weight xs : Int) < limit w n) :
    (sum? w n xs).map value = some xs.sum :=
  reduce_exact hw (.block xs) h

theorem sum_perm (hw : 0 < w) {xs ys : List Int} (hp : xs.Perm ys)
    (h : (weight xs : Int) < limit w n) : sum? w n xs = sum? w n ys :=
  reduce_perm (a := .block xs) (b := .block ys) hw hp h

theorem merge_sum (hw : 0 < w) (xs ys : List Int) (h : (weight (xs ++ ys) : Int) < limit w n) :
    ((sum? w n xs).bind fun x => (sum? w n ys).bind (merge? x)) = sum? w n (xs ++ ys) :=
  reduce_perm (a := .join (.block xs) (.block ys)) (b := .block (xs ++ ys)) hw (.refl _) h

/-- Raw coefficients on the binary32 sum grid, with ten 32-bit words. -/
theorem binary32_budget {xs : List Int} (hk : xs.length ≤ 2 ^ 42)
    (hm : ∀ x ∈ xs, x.natAbs < 2 ^ 277) : (weight xs : Int) < limit 32 9 :=
  bit_budget hk hm (by decide)

/-- Raw coefficients on the binary64 sum grid, with 67 32-bit words. -/
theorem binary64_budget {xs : List Int} (hk : xs.length ≤ 2 ^ 45)
    (hm : ∀ x ∈ xs, x.natAbs < 2 ^ 2098) : (weight xs : Int) < limit 32 66 :=
  bit_budget hk hm (by decide)

/-- Raw coefficients on the binary64 product grid, with 133 32-bit words. -/
theorem binary64_product_budget {xs : List Int} (hk : xs.length ≤ 2 ^ 59)
    (hm : ∀ x ∈ xs, x.natAbs < 2 ^ 4196) : (weight xs : Int) < limit 32 132 :=
  bit_budget hk hm (by decide)

end Silmaril.Numeric.Superaccumulator.Chunked
