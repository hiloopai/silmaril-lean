module

public import Silmaril.Logic.Lem.Library.Word.Operations

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs

variable {w v : Nat}

theorem arithmetic (op : Arithmetic) (x y : BitVec w) : op.run x y = op.spec x y := by
  cases op <;> simp only [Arithmetic.run, Arithmetic.spec]
  case signedDivide => exact BitVec.toInt_inj.mp (by rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt])
  case unsignedDivide => rw [← BitVec.toNat_udiv, BitVec.ofNat_toNat]; simp
  case modulo => rw [← BitVec.toNat_umod, BitVec.ofNat_toNat]; simp
  all_goals rfl

theorem shift_bit (op : Shift) (x : BitVec w) (k i : Nat) (hi : i < w) :
    (op.run x k).getLsbD i = match op with
      | .left => !decide (i < k) && x.getLsbD (i-k)
      | .right => x.getLsbD (k+i)
      | .arithmetic => if k+i < w then x.getLsbD (k+i) else x.msb := by
  cases op <;> simp only [Shift.run, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_sshiftRight, hi, show ¬ w ≤ i by omega, decide_true, decide_false,
    Bool.not_false, Bool.true_and]

theorem right_shifts (x : BitVec w) (k : Nat) :
    Shift.arithmetic.run x k = Shift.right.run x k ↔ k = 0 ∨ x.msb = false := by
  constructor
  · intro eq
    by_cases h : k = 0
    · exact Or.inl h
    right
    cases w with
    | zero => exact BitVec.msb_zero_length x
    | succ n =>
      have high := congrArg (fun v : BitVec (n+1) => v.getLsbD n) eq
      rw [shift_bit _ _ _ n (by omega), shift_bit _ _ _ n (by omega)] at high
      simpa only [show ¬ k + n < n+1 by omega, ↓reduceIte,
        BitVec.getLsbD_of_ge x (k+n) (by omega)] using high
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [shift_bit _ _ _ i hi, shift_bit _ _ _ i hi]
    by_cases bound : k+i < w
    · simp only [bound, ↓reduceIte]
    rcases h with hk | hx
    · omega
    · simp only [bound, ↓reduceIte, hx, BitVec.getLsbD_of_ge x (k+i) (by omega)]

theorem tabulate_bit (w : Nat) (f : Nat → Bool) {i : Nat} (hi : i < w) :
    (tabulate w f).getLsbD i = f i := by
  rw [tabulate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD]

theorem hol_extract (c : HolIndex) (n lo hi : Nat) (x : BitVec w) (i : Nat) :
    ((Backend.hol c).extract n lo hi x).getLsbD i =
      (decide (i < n) && decide (lo+i ≤ hi) && x.getLsbD (lo+i)) := by
  simp only [Backend.extract, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  rw [Bool.and_assoc]
  simp only [show i < hi+1-lo ↔ lo+i ≤ hi by omega]

theorem extract_same (b : Backend) (lo hi : Nat) (h : lo ≤ hi) (x : BitVec w) :
    b.extract (hi-lo+1) lo hi x = x.extractLsb hi lo := by
  cases b with
  | isabelle => rfl
  | hol c =>
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    rw [hol_extract, BitVec.getLsbD_extractLsb]
    simp [lt, show lo+i ≤ hi by omega]

theorem isabelle_update_bit (x : BitVec w) (lo hi : Nat) (y : BitVec v) (i : Nat) (lt : i < w) :
    (Backend.isabelle.update x lo hi y).getLsbD i =
      if i < lo then x.getLsbD i
      else if i < lo+v then y.getLsbD (i-lo) else x.getLsbD (hi+1+(i-lo-v)) := by
  simp only [Backend.update, ofBl, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.reverse_append, List.reverse_drop, List.reverse_take, toBl, List.reverse_reverse,
    List.length_reverse, List.length_ofFn, lt, decide_true, Bool.true_and,
    List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_take, List.getElem?_drop,
    List.length_take, Nat.min_eq_left (show w-(w-lo) ≤ w by omega)]
  by_cases low : i < lo
  · simp [low, lt, show i < w-(w-lo) by omega]
  rw [show w-(w-lo) = lo by omega]
  by_cases mid : i < lo+v
  · simp [low, mid, show i-lo < v by omega]
  simp only [low, mid, ↓reduceIte, show ¬i-lo < v by omega]
  by_cases high : hi+1+(i-lo-v) < w
  · simp [show w-(w-hi-1) = hi+1 by omega, high]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp [show ¬w-(w-hi-1)+(i-lo-v) < w by omega]

theorem update_visible (c : HolIndex) (lo hi : Nat) (pos : 0 < v)
    (matchWidth : min v (w-lo) = min (hi+1-lo) (w-lo)) (x : BitVec w) (y : BitVec v) :
    (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [isabelle_update_bit _ _ _ _ _ lt, Backend.update, tabulate_bit _ _ lt]
  by_cases low : i < lo
  · simp [low, show ¬lo ≤ i by omega]
  by_cases mid : i < lo+v
  · simp [low, mid, show lo ≤ i ∧ i ≤ hi by omega, HolIndex.read, show i-lo < v by omega]
  · simp [low, mid, show ¬i ≤ hi by omega, show hi+1+(i-lo-v) = i by omega]

end Silmaril.Logic.Lem.Library.Word.Proofs
