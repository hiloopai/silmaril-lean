module

public import Silmaril.Logic.Lem.Library.Strings.Defs

/-! # Relating the two decimal recurrences -/

namespace Silmaril.Logic.Lem.Library.Strings.Proofs

private theorem lastDigit (n : Nat) : hex (n % 10) = digit n := by
  rw [hex, ite_eq_left (by omega), digit, Nat.add_comm]

public theorem helper (n : Nat) (acc : List UInt8) (h : n ≠ 0) :
    digits n acc = numToDecString n ++ acc := by
  rw [digits, ite_eq_right h, numToDecString, n2l]
  by_cases small : n < 10
  · rw [ite_eq_left small, show n / 10 = 0 by omega, digits, ite_eq_left rfl]
    simp only [List.map_singleton, List.reverse_singleton, List.singleton_append, lastDigit]
  · rw [ite_eq_right small, helper (n / 10) _ (by omega)]
    simp [numToDecString, lastDigit]
termination_by n

public theorem decimal_eq (n : Nat) : decimal n = numToDecString n := by
  by_cases h : n = 0
  · subst n
    rw [numToDecString, n2l]; rfl
  · rw [decimal, ite_eq_right h, helper n [] h, List.append_nil]

private theorem readDigit (n : Nat) : Numbers.unhex (digit n) % 10 = n % 10 := by
  unfold Numbers.unhex digit
  change (if 48 ≤ (n % 10 + 48) % 256 ∧ (n % 10 + 48) % 256 ≤ 57 then
      (n % 10 + 48) % 256 - 48 else _) % 10 = _
  rw [ite_eq_left (by omega)]
  omega

private theorem readDec (n : Nat) : Numbers.toNum (numToDecString n) = n := by
  rw [numToDecString, n2l]
  by_cases small : n < 10
  · rw [ite_eq_left small]
    simp only [List.map_singleton, List.reverse_singleton, Numbers.toNum, List.foldl_cons,
      List.foldl_nil, lastDigit, readDigit]
    omega
  · rw [ite_eq_right small, List.map_cons, List.reverse_cons, lastDigit]
    simp only [Numbers.toNum, List.foldl_append, List.foldl_cons, List.foldl_nil, readDigit]
    change n % 10 + 10 * Numbers.toNum (numToDecString (n / 10)) = n
    rw [readDec (n / 10)]
    omega
termination_by n

public theorem readDecimal (n : Nat) : Numbers.toNum (decimal n) = n :=
  (congrArg Numbers.toNum (decimal_eq n)).trans (readDec n)

end Silmaril.Logic.Lem.Library.Strings.Proofs
