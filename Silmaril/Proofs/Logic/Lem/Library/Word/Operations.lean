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

theorem update_same (c : HolIndex) (x : BitVec w) (lo hi : Nat) (y : BitVec v)
    (order : lo ≤ hi) (upper : hi < w) (size : v = hi-lo+1) :
    (Backend.hol c).update x lo hi y = Backend.isabelle.update x lo hi y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [Backend.update, tabulate_bit _ _ lt]
  simp only [Backend.update, ofBl, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.reverse_append, List.reverse_drop, List.reverse_take, toBl, List.reverse_reverse,
    List.length_reverse, List.length_ofFn, lt, decide_true, Bool.true_and]
  simp only [show w-(w-lo) = lo by omega, show w-(w-hi-1) = hi+1 by omega,
    List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_take, List.getElem?_drop,
    List.length_take, List.length_ofFn, Nat.min_eq_left (show lo ≤ w by omega)]
  by_cases low : i < lo
  · simp [low, lt, show ¬ lo ≤ i by omega]
  by_cases mid : i ≤ hi
  · simp [low, mid, show lo ≤ i by omega, show i-lo < v by omega, HolIndex.read]
  · simp [low, mid, show ¬ i-lo < v by omega, show hi + 1 + (i-lo-v) = i by omega, lt]

end Silmaril.Logic.Lem.Library.Word.Proofs
