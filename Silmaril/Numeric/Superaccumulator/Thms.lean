module

public import Silmaril.Numeric.Superaccumulator.Defs
public import Silmaril.Numeric.Ieee754.Thms
public import Silmaril.Numeric.Ieee754.Precision.Thms
import Silmaril.Proofs.Numeric.Superaccumulator.Grid
import Silmaril.Proofs.Numeric.Superaccumulator.Reduction
import Silmaril.Proofs.Numeric.Superaccumulator.Reference

/-! # Exact accumulation, capacity and one final IEEE rounding -/

public section

namespace Silmaril.Numeric.Superaccumulator

open Ieee754 Ieee754.Std

variable {F : Interchange} {k : Kind} {α : Type}

/-! ## Alignment and per-term bounds -/

theorem quantum_pos (F : Interchange) (k : Kind) : 0 < quantum F k :=
  Proofs.Numeric.Superaccumulator.quantum_pos F k

theorem termBits_exponent (F : Interchange) :
    F.fmt.qmin + (termBits F .sum : ℤ) = (F.fmt.emax : ℤ) + 1 :=
  Proofs.Numeric.Superaccumulator.termBits_exponent F

theorem quantum_dot (F : Interchange) : quantum F .dot = 2 ^ (2 * F.fmt.qmin) := by
  rw [quantum, pow_two, two_mul, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]

theorem termBits_dot_exponent (F : Interchange) :
    2 * F.fmt.qmin + (termBits F .dot : ℤ) = 2 * ((F.fmt.emax : ℤ) + 1) := by
  change _ + (↑(2 * termBits F .sum) : ℤ) = _
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_add, termBits_exponent]

theorem shift_le (a : Binary F) : shift a ≤ maxShift F :=
  Proofs.Numeric.Superaccumulator.shift_le a

theorem dot_shift_le (a b : Binary F) : shift a + shift b ≤ 2 * maxShift F := by
  rw [two_mul]
  exact Nat.add_le_add (shift_le a) (shift_le b)

theorem significand_lt (a : Binary F) : |significand a| < (2 : ℤ) ^ (F.t + 1) :=
  Proofs.Numeric.Superaccumulator.significand_lt a

theorem dotTerm_eq (a b : Binary F) : dotTerm a b = scalarTerm a * scalarTerm b :=
  Proofs.Numeric.Superaccumulator.dotTerm_eq a b

theorem scalarTerm_lt (a : Binary F) : |scalarTerm a| < (2 : ℤ) ^ termBits F .sum :=
  Proofs.Numeric.Superaccumulator.scalarTerm_lt a

theorem dotTerm_lt (a b : Binary F) : |dotTerm a b| < (2 : ℤ) ^ termBits F .dot :=
  Proofs.Numeric.Superaccumulator.dotTerm_lt a b

theorem scalarTerm_spec (a : Binary F) :
    (scalarTerm a : ℚ) * quantum F .sum = finitePart (scalarSpec a) :=
  Proofs.Numeric.Superaccumulator.scalarTerm_spec a

theorem dotTerm_spec (a b : Binary F) :
    (dotTerm a b : ℚ) * quantum F .dot = finitePart (productSpec (a, b)) :=
  Proofs.Numeric.Superaccumulator.dotTerm_spec a b

theorem scalarSummary_eq (a : Binary F) : scalarSummary a = Summary.ofExact (scalarSpec a) :=
  Proofs.Numeric.Superaccumulator.scalarSummary_eq a

theorem dotSummary_eq (a b : Binary F) :
    dotSummary a b = Summary.ofExact (productSpec (a, b)) :=
  Proofs.Numeric.Superaccumulator.dotSummary_eq a b

/-- The signed grid coordinate decodes exactly, even for subnormals. -/
theorem scalarTerm_finite {a : Binary F} {s : Bool} {x : ℚ} (h : a.datum = .fin s x) :
    (scalarTerm a : ℚ) * quantum F .sum = Std.signed s x := by
  rw [scalarTerm_spec, scalarSpec, h]
  rfl

/-- The dot grid represents the unrounded signed product. -/
theorem dotTerm_finite {a b : Binary F} {s t : Bool} {x y : ℚ}
    (ha : a.datum = .fin s x) (hb : b.datum = .fin t y) :
    (dotTerm a b : ℚ) * quantum F .dot = Std.signed s x * Std.signed t y := by
  rw [← scalarTerm_finite ha, ← scalarTerm_finite hb, dotTerm_eq, Int.cast_mul]
  simp only [quantum, pow_two]
  ac_rfl

/-! ## Full-state invariance, including exceptional inputs -/

theorem merge_assoc (a b c : State F k) : (a.merge b).merge c = a.merge (b.merge c) :=
  Proofs.Numeric.Superaccumulator.merge_assoc a b c

theorem merge_comm (a b : State F k) : a.merge b = b.merge a :=
  Proofs.Numeric.Superaccumulator.merge_comm a b

theorem merge_empty (a : State F k) : a.merge {} = a :=
  Proofs.Numeric.Superaccumulator.merge_empty a

theorem empty_merge (a : State F k) : State.merge {} a = a :=
  Proofs.Numeric.Superaccumulator.empty_merge a

theorem merge_value (a b : State F k) : (a.merge b).value = a.value + b.value :=
  Proofs.Numeric.Superaccumulator.merge_value a b

theorem foldl_merge (f : α → State F k) (xs : List α) (a : State F k) :
    xs.foldl (fun acc x => acc.merge (f x)) a = a.merge (reduce f xs) :=
  Proofs.Numeric.Superaccumulator.foldl_merge f xs a

theorem reduce_cons (f : α → State F k) (x : α) (xs : List α) :
    reduce f (x :: xs) = (f x).merge (reduce f xs) :=
  Proofs.Numeric.Superaccumulator.reduce_cons f x xs

theorem reduce_append (f : α → State F k) (xs ys : List α) :
    reduce f (xs ++ ys) = (reduce f xs).merge (reduce f ys) :=
  Proofs.Numeric.Superaccumulator.reduce_append f xs ys

theorem reduce_perm (f : α → State F k) {xs ys : List α} (h : xs.Perm ys) :
    reduce f xs = reduce f ys :=
  Proofs.Numeric.Superaccumulator.reduce_perm f h

theorem reduction_eq {f : α → State F k} {xs : List α} {a : State F k}
    (h : Reduction f xs a) : a = reduce f xs :=
  Proofs.Numeric.Superaccumulator.reduction_eq h

theorem reduction_reduce (f : α → State F k) (xs : List α) : Reduction f xs (reduce f xs) := by
  induction xs with
  | nil => exact .empty
  | cons x xs ih => rw [reduce_cons]; exact Reduction.join (.leaf x) ih

theorem sumWith_perm (mode : RoundingMode) {xs ys : List (Binary F)} (h : xs.Perm ys) :
    sumWith mode xs = sumWith mode ys := by
  unfold sumWith sumState
  rw [reduce_perm ofScalar h]

theorem dotWith_perm (mode : RoundingMode) {xs ys : List (Binary F × Binary F)} (h : xs.Perm ys) :
    dotWith mode xs = dotWith mode ys := by
  unfold dotWith dotState
  rw [reduce_perm ofPair h]

theorem reduce_total (f : α → State F k) (xs : List α) :
    (reduce f xs).total = (xs.map (fun x => (f x).total)).sum :=
  Proofs.Numeric.Superaccumulator.reduce_total f xs

theorem sumState_total (xs : List (Binary F)) :
    (sumState xs).total = (xs.map scalarTerm).sum :=
  reduce_total ofScalar xs

theorem dotState_total (xs : List (Binary F × Binary F)) :
    (dotState xs).total = (xs.map (fun p => dotTerm p.1 p.2)).sum :=
  reduce_total ofPair xs

/-! ## Signed capacity at any node of the reduction -/

theorem merge_bounded {a b : State F k} (ha : a.Bounded) (hb : b.Bounded) :
    (a.merge b).Bounded :=
  Proofs.Numeric.Superaccumulator.merge_bounded ha hb

theorem reduce_capacity (f : α → State F k) (xs : List α)
    (h : ∀ x, (f x).count = 1 ∧ |(f x).total| < (2 : ℤ) ^ termBits F k) :
    (reduce f xs).count = xs.length ∧ (reduce f xs).Bounded :=
  Proofs.Numeric.Superaccumulator.reduce_capacity f xs h

theorem signed_capacity {a : State F k} (h : a.Bounded) {n : ℕ} (hc : a.count ≤ n) :
    -(2 : ℤ) ^ (width F k n - 1) ≤ a.total ∧ a.total < 2 ^ (width F k n - 1) :=
  Proofs.Numeric.Superaccumulator.signed_capacity h hc

/-- Storing the dense integer at the stated width loses no bits. -/
theorem word_exact {a : State F k} (h : a.Bounded) {n : ℕ} (hc : a.count ≤ n) :
    (BitVec.ofInt (width F k n) a.total).toInt = a.total :=
  BitVec.toInt_ofInt_eq_self (Nat.zero_lt_succ _) (signed_capacity h hc).1 (signed_capacity h hc).2

/-- Modular word addition also recovers the exact merged integer. -/
theorem word_merge {a b : State F k} (ha : a.Bounded) (hb : b.Bounded)
    {n : ℕ} (hc : a.count + b.count ≤ n) :
    (BitVec.ofInt (width F k n) a.total + BitVec.ofInt (width F k n) b.total).toInt =
      (a.merge b).total := by
  rw [← BitVec.ofInt_add]
  exact word_exact (merge_bounded ha hb) hc

theorem sumState_capacity (xs : List (Binary F)) :
    (sumState xs).count = xs.length ∧ (sumState xs).Bounded :=
  reduce_capacity ofScalar xs (fun a => ⟨rfl, scalarTerm_lt a⟩)

theorem dotState_capacity (xs : List (Binary F × Binary F)) :
    (dotState xs).count = xs.length ∧ (dotState xs).Bounded :=
  reduce_capacity ofPair xs (fun p => ⟨rfl, dotTerm_lt p.1 p.2⟩)

/-! ## Decoded specification and packed results -/

theorem reduce_spec (f : α → State F k) (e : α → Exact ℚ) (xs : List α)
    (hv : ∀ x, (f x).value = finitePart (e x))
    (hs : ∀ x, (f x).summary = Summary.ofExact (e x)) :
    (reduce f xs).value = ((xs.map e).map finitePart).sum ∧
      (reduce f xs).summary = referenceSummary (xs.map e) :=
  Proofs.Numeric.Superaccumulator.reduce_spec f e xs hv hs

theorem referenceSummary_eq (es : List (Exact ℚ)) :
    referenceSummary es =
      { pos := es.any (fun e => (Summary.ofExact e).pos)
        neg := es.any (fun e => (Summary.ofExact e).neg)
        posInf := es.any (fun e => (Summary.ofExact e).posInf)
        negInf := es.any (fun e => (Summary.ofExact e).negInf)
        nan := es.any (fun e => (Summary.ofExact e).nan)
        invalid := es.any (fun e => (Summary.ofExact e).invalid) } :=
  Proofs.Numeric.Superaccumulator.referenceSummary_eq es

theorem reference_finite (mode : RoundingMode) (es : List (Exact ℚ))
    (h : ∀ e ∈ es, ∃ s m, e = .num s m) :
    reference mode es = ofSigned (es.map finitePart).sum ((referenceSummary es).zeroSign mode) :=
  Proofs.Numeric.Superaccumulator.reference_finite mode es h

theorem sumState_spec (xs : List (Binary F)) :
    (sumState xs).value = ((xs.map scalarSpec).map finitePart).sum ∧
      (sumState xs).summary = referenceSummary (xs.map scalarSpec) :=
  reduce_spec ofScalar scalarSpec xs scalarTerm_spec scalarSummary_eq

theorem dotState_spec (xs : List (Binary F × Binary F)) :
    (dotState xs).value = ((xs.map productSpec).map finitePart).sum ∧
      (dotState xs).summary = referenceSummary (xs.map productSpec) :=
  reduce_spec ofPair productSpec xs
    (fun p => dotTerm_spec p.1 p.2) (fun p => dotSummary_eq p.1 p.2)

/-- An alternative representation needs only the total and summary to agree. -/
theorem finish_congr {a b : State F k} (ht : a.total = b.total) (hs : a.summary = b.summary)
    (mode : RoundingMode) : a.finish mode = b.finish mode := by
  simp only [State.finish, State.outcome, State.value, ht, hs]

/-- Equality of the complete packed word and all flags, including canonical NaNs. -/
theorem sumWith_eq (mode : RoundingMode) (xs : List (Binary F)) :
    sumWith mode xs = Binary.deliver F mode (reference mode (xs.map scalarSpec)) := by
  unfold sumWith State.finish State.outcome reference
  rw [(sumState_spec xs).1, (sumState_spec xs).2]

theorem dotWith_eq (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    dotWith mode xs = Binary.deliver F mode (reference mode (xs.map productSpec)) := by
  unfold dotWith State.finish State.outcome reference
  rw [(dotState_spec xs).1, (dotState_spec xs).2]

theorem sumWith_spec (mode : RoundingMode) (xs : List (Binary F)) :
    Deliver F.fmt .afterRounding mode (reference mode (xs.map scalarSpec))
      (sumWith mode xs).value.datum (sumWith mode xs).flags := by
  rw [sumWith_eq]
  exact Binary.deliver_spec mode _

theorem dotWith_spec (mode : RoundingMode) (xs : List (Binary F × Binary F)) :
    Deliver F.fmt .afterRounding mode (reference mode (xs.map productSpec))
      (dotWith mode xs).value.datum (dotWith mode xs).flags := by
  rw [dotWith_eq]
  exact Binary.deliver_spec mode _

/-- For finite terms, the delivery theorems specify a single rounding of the
absolute rational sum. Only an exact zero consults the presence bits. -/
theorem reference_round {mode : RoundingMode} {es : List (Exact ℚ)} {d : Datum} {fl : Flags}
    (h : ∀ e ∈ es, ∃ s m, e = .num s m)
    (hd : Deliver F.fmt .afterRounding mode (reference mode es) d fl) :
    let v := (es.map finitePart).sum
    RoundSpec F.fmt .afterRounding mode
      (if v = 0 then (referenceSummary es).zeroSign mode else decide (v < 0)) |v| d fl := by
  rw [reference_finite mode es h] at hd
  by_cases hz : (es.map finitePart).sum = 0 <;>
    simpa only [ofSigned, hz, ↓reduceIte, Deliver, abs_abs] using hd

/-- Apply the shared nearest-even bound once to the final exact magnitude. -/
theorem finish_error {a : State F k} {s : Bool} {x : ℚ}
    (h : a.outcome .nearestTiesToEven = .num s x) (hm : |x| ≤ F.fmt.maxFinite) :
    let r := Precision.nearest F.fmt s |x|
    (a.finish .nearestTiesToEven).value.datum = .fin s r ∧
      |r - abs x| ≤ Precision.errorBound F.fmt |x| := by
  unfold State.finish
  rw [h]
  exact Precision.finite_error (abs_nonneg x) hm (Binary.deliver_spec _ (.num s x))

end Silmaril.Numeric.Superaccumulator
