module

public import Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms
import all Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Defs
import all Silmaril.Logic.Lem.Library.Numbers.Decimal.Source

/-! # Reading the two closed list folds in the parser's runtime -/

namespace Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle.Proofs
open scoped Shallow

private abbrev Bytes := List UInt8

-- Each compiled list fold retains the suffix and its curried answer.
-- The recursive reference in the step applies that answer to the suffix.
private def step {α : Type} (f : UInt8 → α → α) (b : UInt8) (p : Bytes × (Bytes → α)) :
    Bytes × (Bytes → α) :=
  (b :: p.1, fun _ => f b (p.2 p.1))

private def run {α : Type} (f : UInt8 → α → α) (z : α) (xs : Bytes) :=
  (xs.foldr (step f) ([], fun _ => z)).2 xs

private theorem run_cons {α : Type} (f : UInt8 → α → α) (z : α) (b : UInt8) (xs : Bytes) :
    run f z (b :: xs) = f b (run f z xs) := by
  have tail : (xs.foldr (step f) ([], fun _ => z)).1 = xs := by
    induction xs <;> simp_all [step]
  simp only [run, List.foldr_cons, step, tail]

private def rev := run (fun b (r : Bytes → Bytes) ys => r (b :: ys)) id

private theorem rev_eq (xs : Bytes) : rev xs [] = xs.reverse :=
  Lists.Equations.reverse_eq rev (by intro; rfl) (by intros; rw [rev, run_cons]) xs

private def digit := Digits.integerOfChar .isabelle (.inr rfl)
private def aux := run (fun b n => digit b + 10 * n) 0

private theorem digit_code : integerOfChar = digit := by lem_rfl
private theorem helper_code : integerOfStringHelper = aux := by lem_rfl

public theorem digit_eq (b : UInt8) : integerOfChar b = ofChar 0 b := by
  rw [digit_code, digit, Digits.equation]

private theorem aux_eq (xs : Bytes) : aux xs = helper 0 xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [aux, run_cons]
    change digit b + 10 * aux bs = ofChar 0 b + 10 * helper 0 bs
    rw [ih, digit, Digits.equation]

public theorem helper_eq (xs : List UInt8) : integerOfStringHelper xs = helper 0 xs := by
  rw [helper_code, aux_eq]

private theorem empty : integerOfString [] = 0 := by lem_rfl
private theorem cons (b : UInt8) (bs : Bytes) :
    integerOfString (b :: bs) = if HOL4.checkByte b then -(aux (rev bs [])) else aux (rev (b :: bs) []) := by lem_rfl

public theorem equation (s : List UInt8) : integerOfString s = Decimal.isabelle 0 s := by
  cases s with
  | nil => rw [empty]; rfl
  | cons b bs =>
    rw [cons, rev_eq, rev_eq, aux_eq, aux_eq]
    by_cases h : b = 45 <;> simp [h, HOL4.check_iff, Decimal.isabelle, magnitude, signed]

end Silmaril.Logic.Lem.Library.Numbers.Decimal.Source.Isabelle.Proofs
