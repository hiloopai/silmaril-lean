module

public import Silmaril.Numeric.Superaccumulator.Binned.Packed.Defs
public import Silmaril.Numeric.Superaccumulator.Binned.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Binned.Packed.Exact

/-! # Packed reduction, IEEE interpretation and storage bounds -/

public section

namespace Silmaril.Numeric.Superaccumulator.Binned

open Ieee754 Ieee754.Std

variable {F : Interchange}

theorem unpack_fits (x : Binary F) (t : Term) (h : unpack? x = some t) :
    t.Fits (lastIndex F) F.fmt.prec :=
  Proofs.Numeric.Superaccumulator.Binned.unpack_fits x t h

theorem product_fits (x y : Binary F) (t : Term) (h : product? x y = some t) :
    t.Fits (lastIndex F + lastIndex F) (F.fmt.prec + F.fmt.prec) :=
  Proofs.Numeric.Superaccumulator.Binned.product_fits x y t h

theorem unpack_exact (x : Binary F) :
    (unpack? x).map (fun t => (t.grid : ℚ) * quantum F) = finiteValue? x :=
  Proofs.Numeric.Superaccumulator.Binned.unpack_exact x

theorem product_exact (x y : Binary F) :
    (product? x y).map (fun t => (t.grid : ℚ) * quantum F ^ 2) =
      exactProduct? (x, y) :=
  Proofs.Numeric.Superaccumulator.Binned.product_exact x y

/-- Includes empty inputs and rejection of any nonfinite encoding. -/
theorem sum_exact (xs : List (Binary F)) :
    (sum? xs).map (scaled (quantum F)) = (xs.mapM finiteValue?).map List.sum :=
  Proofs.Numeric.Superaccumulator.Binned.sum_exact xs

/-- Each product is exact even outside the finite or subnormal range of F. -/
theorem dot_exact (xs : List (Binary F × Binary F)) :
    (dot? xs).map (scaled (quantum F ^ 2)) = (xs.mapM exactProduct?).map List.sum :=
  Proofs.Numeric.Superaccumulator.Binned.dot_exact xs

theorem sum_bounds {xs : List (Binary F)} {a : Acc} (h : sum? xs = some a) :
    Valid (lastIndex F) F.fmt.prec a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length :=
  collect_bounds unpack? unpack_fits h

theorem dot_bounds {xs : List (Binary F × Binary F)} {a : Acc} (h : dot? xs = some a) :
    Valid (lastIndex F + lastIndex F) (F.fmt.prec + F.fmt.prec) a ∧ a.size ≤ xs.length ∧
      ∀ (i : Nat) (b : Bin), a[i]? = some b → b.count ≤ xs.length :=
  collect_bounds (fun xy : Binary F × Binary F => product? xy.1 xy.2)
    (fun xy => product_fits xy.1 xy.2) h

/-- Fixed capacity for any bin with at most n contributing terms. -/
theorem bin_capacity {last p n i : Nat} {a : Acc} {b : Bin}
    (h : Valid last p a) (hb : a[i]? = some b) (hn : b.count ≤ n) :
    (BitVec.ofInt (p + Nat.clog 2 n + 1) b.coeff).toInt = b.coeff ∧
      (BitVec.ofNat (Nat.clog 2 (n + 1)) b.count).toNat = b.count := by
  refine ⟨bin_roundtrip h hb (hn.trans (Nat.le_pow_clog (by decide) n)), ?_⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact (Nat.lt_succ_of_le hn).trans_le (Nat.le_pow_clog (by decide) (n + 1))

theorem sum_perm {xs ys : List (Binary F)} (h : xs.Perm ys) : sum? xs = sum? ys :=
  collect_perm unpack? h

theorem dot_perm {xs ys : List (Binary F × Binary F)} (h : xs.Perm ys) : dot? xs = dot? ys :=
  collect_perm (fun xy : Binary F × Binary F => product? xy.1 xy.2) h

end Silmaril.Numeric.Superaccumulator.Binned
