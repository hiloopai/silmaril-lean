module

public import Silmaril.Logic.Lem.Library.Word.Bodies.Natural
public import Silmaril.Logic.Lem.Library.Word.SequenceLaws
import Silmaril.Proofs.Logic.Lem.Library.Word.Bodies.Lists
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context

public section
namespace Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
open scoped Shallow
set_option maxRecDepth 60000
variable {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target)
  (f : Digits) (a : List Bool) (n : Nat)

private theorem eq_code (m : Nat) :
    eqNatural s t n m = if decide (n < m) then false else decide (n ≤ m) := by lem_rfl

theorem eqNatural_eq (m : Nat) : eqNatural s t n m = (n == m) := by
  rw [eq_code]
  apply Bool.eq_iff_iff.mpr
  by_cases h : n < m <;> simp [h] <;> omega

private theorem digit_code : digitStep s t f a n =
    if decide (n > 0) then f (eqNatural s t (n % 2) 1 :: a) (n / 2) else Dependencies.reverse s t a := by lem_rfl

theorem digitStep_eq : digitStep s t f a n =
    if n = 0 then a.reverse else f ((n % 2 == 1) :: a) (n / 2) := by
  rw [digit_code, eqNatural_eq, Dependencies.Proofs.reverse_value]
  cases n <;> simp

theorem extract_fixed : digitStep s t (extract s t) = extract s t := by
  funext a n
  change digitStep s t (runDigits (digitStep s t)) a n = runDigits (digitStep s t) a n
  conv_rhs => rw [runDigits, digitStep_eq]
  rw [digitStep_eq]
  by_cases e : n = 0
  · simp only [e, ↓reduceIte]
  · have lt : n / 2 < n := by omega
    simp only [e, lt, ↓reduceIte]

theorem digitStep_iff :
    digitStep s t f = f ↔ f = (fun a n => a.reverse ++ BitSeq.digits n) := by
  constructor
  · intro h; funext a n
    induction n using Nat.strongRecOn generalizing a with
    | ind n ih =>
      rw [← h, digitStep_eq, BitSeq.digits]
      by_cases e : n = 0
      · simp only [e, ↓reduceIte, List.append_nil]
      · simp only [e, ↓reduceIte]
        rw [ih (n / 2) (by omega)]
        simp
  · rintro rfl
    funext a n
    rw [digitStep_eq, BitSeq.digits.eq_1 n]
    split <;> simp

end Silmaril.Logic.Lem.Library.Word.Bodies.Proofs
