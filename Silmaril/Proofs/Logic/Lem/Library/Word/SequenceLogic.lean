module

public import Silmaril.Logic.Lem.Library.Word.SequenceOps
public import Silmaril.Logic.Lem.Library.Word.Laws
import Silmaril.Proofs.Logic.Lem.Library.Word.Sequence

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
open BitSeq
variable {n i : Nat}

private theorem projected (x : BitSeq) (lt : i < n) :
    (machine n x).getLsbD i = x.clean.low.getD i x.sign := integer_bit _ _ lt

private theorem raw (x : BitSeq) (lt : i < n) :
    (machine n x).getLsbD i = x.prefixBits.getD i x.sign :=
  (projected x lt).trans (trim_get _ _ _)

private theorem filled (x : BitSeq) {k} (lk : x.low.length ≤ k) (ik : i < k) :
    (boolList k x)[i]? = some (x.low.getD i x.sign) := by
  rw [boolList, List.take_of_length_le lk, List.getElem?_append]
  by_cases h : i < x.low.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD, show i-x.low.length < k-x.low.length by omega]

private theorem zip_bit (op : Bool → Bool → Bool) (x y : BitSeq) {k : Nat}
    (a : x.low.length ≤ k) (b : y.low.length ≤ k) :
    ((boolList k x).zipWith op (boolList k y)).getD i (op x.sign y.sign) =
      op (x.low.getD i x.sign) (y.low.getD i y.sign) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  by_cases h : i < k
  · rw [filled x a h, filled y b h]; rfl
  · simp [length_boolList, List.getD_eq_getElem?_getD, h,
      show ¬ i < x.low.length by omega, show ¬ i < y.low.length by omega]

private theorem combined_prefix (x y : BitSeq) (s : Bool) (bs : List Bool)
    (h : bs.length ≤ max x.clean.low.length y.clean.low.length) :
    (BitSeq.mk (joinLen x y) s bs).prefixBits = bs := by
  cases ex : x.len with
  | none => simp [prefixBits, joinLen, ex]
  | some m =>
    cases ey : y.len with
    | none => simp [prefixBits, joinLen, ex, ey]
    | some n =>
      have xm := clean_length x ex
      have yn := clean_length y ey
      simp [prefixBits, joinLen, ex, ey, List.take_of_length_le (show bs.length ≤ max m n - 1 by omega)]

private theorem combined_bit (op : Bool → Bool → Bool) (x y : BitSeq) (lt : i < n) :
    (machine n (combine op x y)).getLsbD i =
      op ((machine n x).getLsbD i) ((machine n y).getLsbD i) := by
  rw [projected x lt, projected y lt]
  unfold combine
  simp only [machine, BitSeq.clean_value]
  rw [← machine, raw _ lt, combined_prefix x y _ _ (by simp [length_boolList])]
  exact zip_bit op x.clean y.clean (Nat.le_max_left ..) (Nat.le_max_right ..)

theorem combine_machine (op : LogicOp) (x y : BitSeq) (n : Nat) :
    machine n (combine (logical op) x y) = op.run (machine n x) (machine n y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [combined_bit _ x y lt, LogicOp.bit]
  cases op <;> rfl

theorem complement_machine (x : BitSeq) (n : Nat) :
    machine n (complement x) = ~~~(machine n x) := by
  have pref : (complement x).prefixBits = x.prefixBits.map Bool.not := by
    cases h : x.len <;> simp [complement, prefixBits, h]
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [BitVec.getLsbD_not, raw _ lt, raw _ lt, pref]
  simp [lt, complement, List.getD_eq_getElem?_getD]

private theorem machine_clean (x : BitSeq) : machine n x.clean = machine n x := by
  rw [machine, BitSeq.clean_value, machine]

private theorem finite_bit (x : BitSeq) (len : x.len = some n) (lt : i < n) :
    (machine n x).getLsbD i = if i = n-1 then x.sign else x.low.getD i x.sign := by
  have eq := BitSeq.test_finite x len lt
  simpa [testBit, len, machine, show ¬ i ≥ n by omega, ← apply_ite] using eq.symm

theorem machine_sign (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (machine n x).msb = x.sign := by
  rw [BitVec.msb_eq_getLsbD_last, finite_bit x len (by omega), ite_eq_left rfl]

theorem shiftLeft_machine (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftLeft x k) = Word.setBit (Shift.left.run (machine n x) k) (n-1) x.sign := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [shiftLeft, machine_clean, len, finite_bit _ rfl lt, setBit_bit _ _ _ _ lt]
  by_cases top : i = n-1
  · simp [top]
  rw [ite_eq_right top, ite_eq_right (Ne.symm top), Shift.bit _ _ _ _ lt]
  change (List.replicate k false ++ x.low).getD i x.sign = _
  rw [finite_bit x len (by omega : i-k < n), ite_eq_right (by omega)]
  by_cases pad : i < k <;> simp [List.getD_eq_getElem?_getD, List.getElem?_append, pad]

private theorem arithmetic_bit (x : BitSeq) (k : Nat) (len : x.len = some n) (lt : i < n) :
    (Shift.arithmetic.run (machine n x) k).getLsbD i = x.clean.low.getD (k+i) x.sign := by
  rw [Shift.bit _ _ _ _ lt]
  by_cases h : k+i < n
  · exact (ite_eq_left h).trans (projected x h)
  · have lk := clean_length x len
    simp [h, machine_sign x len (by omega), List.getD_eq_getElem?_getD, show ¬ k+i < x.clean.low.length by omega]

theorem shiftArithmetic_machine (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftArithmetic x k) = Shift.arithmetic.run (machine n x) k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [shiftArithmetic, machine_clean, len, finite_bit _ rfl lt, arithmetic_bit _ _ len lt]
  have lk := clean_length x len
  by_cases top : i = n-1
  · simp [top, List.getD_eq_getElem?_getD, show ¬ k+(n-1) < x.clean.low.length by omega]
  · simp [top, List.getD_eq_getElem?_getD]

theorem shiftLogical_machine (x : BitSeq) (k : Nat) (len : x.len = some n) (hk : k ≠ 0) :
    machine n (shiftLogical x k) = Word.setBit (Shift.arithmetic.run (machine n x) k) (n-1) false := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  simp only [shiftLogical, hk, ↓reduceIte, len, machine_clean]
  rw [finite_bit _ rfl lt, setBit_bit _ _ _ _ lt, arithmetic_bit _ _ len lt]
  by_cases top : i = n-1
  · simp [top]
  rw [ite_eq_right top, ite_eq_right (Ne.symm top)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_drop]
  by_cases h : i < x.clean.low.length-k
  · simp [h, show k+i < x.clean.low.length by omega]
  · simp [h, show ¬ k+i < x.clean.low.length by omega, show i-(x.clean.low.length-k) < n by omega]

theorem shiftLeft_iff (x : BitSeq) (k : Nat) (len : x.len = some n) (pos : 0 < n) :
    machine n (shiftLeft x k) = Shift.left.run (machine n x) k ↔
      (Shift.left.run (machine n x) k).msb = x.sign := by
  rw [shiftLeft_machine x k len, BitVec.msb_eq_getLsbD_last]
  constructor
  · intro h
    have eq := congrArg (fun z : BitVec n => z.getLsbD (n-1)) h
    rw [setBit_bit _ _ _ _ (by omega), ite_eq_left rfl] at eq
    exact eq.symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [setBit_bit _ _ _ _ lt]
    split <;> simp_all

theorem shiftLogical_iff (x : BitSeq) (k : Nat) (len : x.len = some n) :
    machine n (shiftLogical x k) = Shift.right.run (machine n x) k ↔
      x.sign = false ∨ k ≤ 1 ∨ n ≤ 1 := by
  by_cases hk : k = 0
  · simp [shiftLogical, hk, machine_clean, Shift.run]
  rw [shiftLogical_machine x k len hk]
  constructor
  · intro h
    by_cases hw : k ≤ 1 ∨ n ≤ 1
    · exact .inr hw
    left
    have lt : n-2 < n := by omega
    have ge : n ≤ k+(n-2) := by omega
    have eq := congrArg (fun z : BitVec n => z.getLsbD (n-2)) h
    rw [setBit_bit _ _ _ _ lt, ite_eq_right (by omega), Shift.bit _ _ _ _ lt, Shift.bit _ _ _ _ lt] at eq
    simpa only [Nat.not_lt_of_ge ge, ↓reduceIte, machine_sign x len (by omega),
      BitVec.getLsbD_of_ge _ _ ge] using eq
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [setBit_bit _ _ _ _ lt, Shift.bit _ _ _ _ lt, Shift.bit _ _ _ _ lt]
    by_cases top : n-1 = i
    · simp only [top, ↓reduceIte, BitVec.getLsbD_of_ge _ _ (show n ≤ k+i by omega)]
    by_cases inside : k+i < n
    · simp [top, inside]
    have sign : x.sign = false := h.resolve_right (by omega)
    simp only [top, inside, ↓reduceIte, machine_sign x len (by omega), sign,
      BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt inside)]

theorem machine_bitlist (x : BitSeq) (len : x.len = some n) :
    toBl (machine n x) = (boolList n x.clean).reverse := by
  unfold toBl
  congr 1
  apply List.ext_getElem?
  intro i
  by_cases h : i < n
  · rw [filled x.clean (by have := clean_length x len; omega) h]
    rw [List.getElem?_ofFn, dite_eq_left h, projected x h]
    rfl
  · simp [length_boolList, h]

private theorem update_bit (xs : List Bool) (s b : Bool) (i j : Nat) :
    ((if i < xs.length then xs else xs ++ List.replicate i s).set i b).getD j s =
      if i = j ∧ xs ≠ [] then b else xs.getD j s := by
  by_cases e : xs = []
  · simp [e, List.getD_eq_getElem?_getD, List.getElem?_set]
    rw [List.getElem?_replicate]; split <;> grind
  have pos : xs.length > 0 := List.length_pos_iff.mpr e
  by_cases h : i < xs.length <;> by_cases same : i = j
  · subst j; simp [h, e, List.getD_eq_getElem?_getD]
  · simp [h, same, List.getD_eq_getElem?_getD]
  · subst j; simp [h, e, List.getD_eq_getElem?_getD, pos]
  · simp [h, same, List.getD_eq_getElem?_getD, List.getElem?_append]
    split <;> simp_all
    rw [List.getElem?_replicate]; split <;> rfl

theorem setBit_machine (x : BitSeq) (len : x.len = some n) (i : Nat) (b : Bool) :
    machine n (BitSeq.setBit x i b) =
      if i < n-1 ∧ x.low ≠ [] then Word.setBit (machine n x) i b else machine n x := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitSeq.setBit, machine_clean, len, finite_bit _ rfl hj, update_bit]
  by_cases h : i < n-1 ∧ x.low ≠ []
  · rw [ite_eq_left h, setBit_bit _ _ _ _ hj, finite_bit x len hj]
    grind
  · rw [ite_eq_right h, finite_bit x len hj]
    grind

theorem clean_eq_iff (x y : BitSeq) :
    x.clean = y.clean ↔ x.len = y.len ∧ x.toInteger = y.toInteger := by
  constructor
  · intro h
    exact ⟨show x.clean.len = y.clean.len from congrArg BitSeq.len h, by rw [← BitSeq.clean_value x, h, BitSeq.clean_value]⟩
  · rintro ⟨hl, hv⟩
    have eq := congrArg infinite hv
    simp only [toInteger, clean, BitSeq.integer_trim, BitSeq.infinite_integer] at eq
    have same := congrArg (fun z : BitSeq => {z with len := x.len}) eq
    simpa only [clean, hl] using same

theorem machine_exact (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (machine n x).toInt = x.toInteger := by
  have h := clean_length x len
  exact integer_fits _ _ (by omega : x.clean.low.length < n)

theorem sequence_roundtrip (x : BitSeq) (len : x.len = some n) (pos : 0 < n) :
    (fromInteger (some n) (machine n x).toInt).clean = x.clean := by
  obtain ⟨size, eq⟩ := fromInteger_finite (machine n x).toInt pos
  rw [BitVec.ofInt_toInt] at eq
  exact (clean_eq_iff _ x).mpr ⟨size.trans len.symm, eq.trans (machine_exact x len pos)⟩

end Silmaril.Logic.Lem.Library.Word.Proofs
