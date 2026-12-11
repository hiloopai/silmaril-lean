module

public import Silmaril.Logic.Lem.Library.Word.Sequence

public section
namespace Silmaril.Logic.Lem.Library.Word.Proofs
open BitSeq

theorem integer_cons (s b : Bool) (bs : List Bool) :
    integer s (b :: bs) = integer s bs * 2 + b.toInt := by
  cases s <;> cases b <;> simp [integer, unsigned] <;> omega

theorem integer_eq (s : Bool) (bs : List Bool) :
    integer s bs = (signedBits s bs).toInt := by
  induction bs with
  | nil => cases s <;> decide
  | cons b bs ih =>
    rw [integer_cons, ih]
    simp [signedBits, BitVec.ofBoolListLE, BitVec.toInt_concat]

private theorem trim_spec_aux (s : Bool) (bs : List Bool) :
    ∃ k, bs = List.replicate k s ++ bs.dropWhile (· == s) := by
  induction bs with
  | nil => exact ⟨0, rfl⟩
  | cons b bs ih =>
    if h : b = s then
      obtain ⟨k, hk⟩ := ih
      exact ⟨k+1, by simpa [h, List.replicate_succ] using congrArg (List.cons s) hk⟩
    else exact ⟨0, by simp [h]⟩

theorem trim_spec (s : Bool) (bs : List Bool) :
    ∃ k, bs = trim s bs ++ List.replicate k s := by
  obtain ⟨k, h⟩ := trim_spec_aux s bs.reverse
  exact ⟨k, by simpa [trim] using congrArg List.reverse h⟩

private theorem integer_fill (s : Bool) (k : Nat) :
    integer s (List.replicate k s) = integer s [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, integer_cons, ih]; cases s <;> decide

private theorem integer_pad (s : Bool) (bs : List Bool) (k : Nat) :
    integer s (bs ++ List.replicate k s) = integer s bs := by
  induction bs with
  | nil => exact integer_fill s k
  | cons b bs ih => simp only [List.cons_append, integer_cons, ih]

theorem integer_trim (s : Bool) (bs : List Bool) : integer s (trim s bs) = integer s bs := by
  obtain ⟨k, hk⟩ := trim_spec s bs
  exact (integer_pad s _ k).symm.trans (congrArg (integer s) hk.symm)

theorem trim_get (s : Bool) (bs : List Bool) (i : Nat) :
    (trim s bs).getD i s = bs.getD i s := by
  obtain ⟨k, hk⟩ := trim_spec s bs
  conv => rhs; rw [hk]
  clear hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> simp_all
  rw [List.getElem?_replicate]; split <;> rfl

theorem digits_value (n : Nat) : integer false (digits n) = n := by
  induction n using digits.induct with
  | case1 => rw [digits]; rfl
  | case2 n h ih =>
    rw [digits, ite_eq_right h, integer_cons, ih]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with eq | eq <;> simp [eq] <;> omega

theorem infinite_value (i : Int) : (infinite i).toInteger = i := by
  cases i with
  | ofNat n =>
    simp only [infinite, toInteger, clean, prefixBits, integer_trim, digits_value]; rfl
  | negSucc n =>
    simp only [infinite, toInteger, clean, prefixBits, integer_trim]
    have h := digits_value n
    simp [integer] at h
    simp [integer, List.map_map, Function.comp_def, h]; omega

private theorem drop_twice (s : Bool) (bs : List Bool) :
    ((bs.dropWhile (· == s)).dropWhile (· == s)) = bs.dropWhile (· == s) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => by_cases h : b = s <;> simp [h, ih]

private theorem trim_twice (s : Bool) (bs : List Bool) : trim s (trim s bs) = trim s bs := by
  simp [trim, drop_twice]

private theorem trim_length (s : Bool) (bs : List Bool) : (trim s bs).length ≤ bs.length := by
  obtain ⟨k, h⟩ := trim_spec s bs
  have eq := congrArg List.length h
  simp only [List.length_append, List.length_replicate] at eq
  omega

theorem clean_length (x : BitSeq) {n} (h : x.len = some n) :
    x.clean.low.length ≤ n-1 := by
  simp only [clean, prefixBits, h]
  exact Nat.le_trans (trim_length ..) (List.length_take_le ..)

theorem clean_twice (x : BitSeq) : x.clean.clean = x.clean := by
  have h : x.clean.prefixBits = x.clean.low := by
    cases eq : x.len with
    | none => simp [prefixBits, clean, eq]
    | some n =>
      rw [prefixBits, show x.clean.len = some n from eq]
      exact List.take_of_length_le (clean_length x eq)
  unfold clean at h ⊢
  rw [h, trim_twice]

theorem clean_test (x : BitSeq) (i : Nat) : x.clean.testBit i = x.testBit i := by
  simp only [testBit, clean, trim_get, prefixBits]
  cases x.len with
  | none => rfl
  | some n =>
    by_cases h : i < n-1
    · simp [List.getD_eq_getElem?_getD, h]
    · by_cases k : i ≥ n
      · simp [k]
      · simp [show i = n-1 by omega]

theorem resize_zero (x : BitSeq) : resize (some 0) x = x.clean := by
  rcases x with ⟨_ | (_ | n), s, bs⟩ <;> simp [resize, clean]

private theorem last_sign (s : Bool) (bs : List Bool) : (signedBits s bs).msb = s := by
  rw [BitVec.msb_eq_getLsbD_last, signedBits, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD]

theorem integer_bit (s : Bool) (bs : List Bool) {n i : Nat} (lt : i < n) :
    (BitVec.ofInt n (integer s bs)).getLsbD i = bs.getD i s := by
  rw [integer_eq, ← BitVec.signExtend, BitVec.getLsbD_signExtend, last_sign]
  simp only [lt, decide_true, Bool.true_and, List.length_append, List.length_singleton]
  by_cases h : i < bs.length
  · simp only [show i < bs.length+1 by omega, ite_true, signedBits, BitVec.getLsbD_ofBoolListLE]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]
  · by_cases e : i = bs.length
    · subst i
      simp only [signedBits, BitVec.getLsbD_ofBoolListLE]
      simp [List.getD_eq_getElem?_getD]
    · simp [show ¬ i < bs.length+1 by omega, List.getD_eq_getElem?_getD, h]

theorem integer_fits (s : Bool) (bs : List Bool) {n} (fit : bs.length < n) :
    (BitVec.ofInt n (integer s bs)).toInt = integer s bs := by
  rw [integer_eq, ← BitVec.signExtend]
  exact BitVec.toInt_signExtend_of_le (by simp; omega)

private theorem finite_value (n : Nat) (s : Bool) (bs : List Bool) (fit : bs.length < n) :
    (BitSeq.mk (some n) s bs).toInteger = integer s bs := by
  simp [toInteger, clean, prefixBits, integer_trim, List.take_of_length_le (show bs.length ≤ n-1 by omega)]

theorem clean_value (x : BitSeq) : x.clean.toInteger = x.toInteger := by
  simp only [toInteger, clean_twice]; rfl

private theorem truncated (s t : Bool) (bs ys : List Bool) (n : Nat) (len : ys.length+1 = n)
    (h : (bs ++ [s]).take n = ys ++ [t]) :
    (BitVec.ofInt n (integer s bs)).toInt = integer t ys := by
  rw [← integer_fits t ys (n := n) (by omega)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  rw [integer_bit s bs lt, integer_bit t ys lt]
  have hi := congrArg (fun a : List Bool => a[i]?) h
  have len' := congrArg List.length h
  simp only [List.length_take, List.length_append, List.length_singleton] at len'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, lt, ite_true, List.getElem?_append] at hi ⊢
  by_cases hb : i < bs.length <;> by_cases hy : i < ys.length
  · simp_all
  · simp_all [show i = ys.length by omega]
  · omega
  · simp_all [show i = bs.length by omega, show ys.length = bs.length by omega]

theorem resize_value (x : BitSeq) {n} (pos : 0 < n) :
    (resize (some n) x).len = some n ∧
      (resize (some n) x).toInteger = (BitVec.ofInt n x.toInteger).toInt := by
  have val : x.toInteger = integer x.clean.sign x.clean.low := rfl
  simp only [resize, val]
  split
  next h =>
    have fit : x.clean.low.length < n := by
      cases eq : x.len with
      | none => simp [clean, eq] at h
      | some k =>
        have bound := clean_length x eq
        simp [clean, eq] at h
        omega
    exact ⟨rfl, (finite_value _ _ _ fit).trans (integer_fits _ _ fit).symm⟩
  next =>
    by_cases fits : x.clean.low.length < n
    · have hl : (x.clean.low ++ [x.clean.sign]).length ≤ n := by simp; omega
      rw [List.take_of_length_le hl]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
      exact ⟨rfl, (clean_value _).trans ((finite_value _ _ _ fits).trans (integer_fits _ _ fits).symm)⟩
    · let bs := (x.clean.low ++ [x.clean.sign]).take n
      have hl : bs.length = n := by simp [bs]; omega
      have ex : ∃ s ys, bs = ys ++ [s] := by
        cases hs : bs.getLast? with
        | none => simp [List.getLast?_eq_none_iff.mp hs] at hl; omega
        | some s => exact ⟨s, List.getLast?_eq_some_iff.mp hs⟩
      obtain ⟨s, ys, eq⟩ := ex
      have hk : ys.length+1 = n := by simpa [eq] using hl
      unfold bs at eq
      rw [eq]
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
      exact ⟨rfl, (clean_value _).trans ((finite_value n s ys (by omega)).trans (truncated _ _ _ _ n hk eq).symm)⟩

private theorem drop_snoc (bs : List Bool) (s b : Bool) :
    ((bs ++ [b]).dropWhile (· == s)) =
      if bs.dropWhile (· == s) = [] ∧ b = s then [] else bs.dropWhile (· == s) ++ [b] := by
  induction bs with
  | nil => by_cases h : b = s <;> simp [h]
  | cons c bs ih => by_cases h : c = s <;> simp [h, ih]

private theorem trim_cons (s b : Bool) (bs : List Bool) :
    trim s (b :: bs) = if trim s bs = [] ∧ b = s then [] else b :: trim s bs := by
  unfold trim
  rw [List.reverse_cons, drop_snoc]
  split <;> simp_all

private theorem digits_empty (n : Nat) : digits n = [] ↔ n = 0 := by
  rw [digits]; split <;> simp_all

private theorem digits_next (n : Nat) (b : Bool) :
    digits (n*2+b.toNat) = if n = 0 ∧ b = false then [] else b :: digits n := by
  rw [digits]
  cases b <;> simp [show (n*2+1)/2 = n by omega, show (n*2+1)%2 = 1 by omega]
  simp only [show n * 2 = 0 ↔ n = 0 by omega]

private theorem infinite_next (i : Int) (b : Bool) :
    infinite (i*2+b.toInt) =
      let y := infinite i
      { y with low := if y.low = [] ∧ b = y.sign then [] else b :: y.low } := by
  cases i with
  | ofNat n =>
    rw [show Int.ofNat n * 2 + b.toInt = Int.ofNat (n*2+b.toNat) by cases b <;> simp <;> omega]
    simp only [infinite, digits_next, digits_empty]
  | negSucc n =>
    rw [show Int.negSucc n * 2 + b.toInt = Int.negSucc (n*2+(!b).toNat) by cases b <;> simp <;> omega]
    simp only [infinite, digits_next]
    cases b <;> by_cases h : n = 0 <;> simp [digits_empty, h]

theorem infinite_integer (s : Bool) (bs : List Bool) :
    infinite (integer s bs) = ⟨none, s, trim s bs⟩ := by
  induction bs with
  | nil =>
    have hz : digits 0 = [] := (digits_empty _).mpr rfl
    cases s
    · change infinite (.ofNat 0) = _; simp [infinite, trim, hz]
    · change infinite (.negSucc 0) = _; simp [infinite, trim, hz]
  | cons b bs ih => rw [integer_cons, infinite_next, ih, trim_cons]

theorem test_finite (x : BitSeq) {n i} (h : x.len = some n) (lt : i < n) :
    x.testBit i = some ((BitVec.ofInt n x.toInteger).getLsbD i) := by
  rw [← clean_test x i, testBit, show x.clean.len = some n from h, toInteger, integer_bit _ _ lt]
  simp only [show ¬ i ≥ n by omega, ite_false, show x.clean.sign = x.sign from rfl]
  by_cases top : i = n-1
  · have short := clean_length x h
    simp [top, List.getD_eq_getElem?_getD, show ¬ n-1 < x.clean.low.length by omega]
  · simp [top]

end Silmaril.Logic.Lem.Library.Word.Proofs
