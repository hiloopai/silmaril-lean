module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Check
import Silmaril.Logic.ACL2.X86Run.Status.EnvironmentThms
import Silmaril.Logic.ACL2.Standard.Objects.Thms
import Silmaril.Logic.ACL2.Standard.IntegerBits.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddIp

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.AddIp

private theorem less_integer (a b : Int) :
    (integer a).less (integer b) = ofBool (decide (a < b)) := by
  have h : Rat.ofInt a < Rat.ofInt b ↔ a < b := Rat.intCast_lt_intCast
  change ofBool (decide (Rat.ofInt a < Rat.ofInt b ∨
    (Rat.ofInt a = Rat.ofInt b ∧ (0 : Rat) < 0))) = _
  simp only [lt_irrefl, and_false, or_false, h]

private theorem add_integer (a b : Int) :
    (integer a).binaryAdd (integer b) = integer (a + b) := by
  have h := Rat.intCast_add a b
  change Rat.ofInt (a + b) = Rat.ofInt a + Rat.ofInt b at h
  change ofParts (Rat.ofInt a + Rat.ofInt b) (0 + 0) = rational (Rat.ofInt (a + b))
  rw [Rat.add_zero, ofParts_zero, ← h]

private theorem mul_integer (a b : Int) :
    (integer a).binaryMul (integer b) = integer (a * b) := by
  change ofParts (Rat.ofInt a * Rat.ofInt b - 0 * 0) (Rat.ofInt a * 0 + 0 * Rat.ofInt b) =
    rational (Rat.ofInt (a * b))
  simp

private theorem integer_eq (a b : Int) : integer a = integer b ↔ a = b :=
  ⟨fun h => by simpa only [integerFix_integer] using congrArg integerFix h, congrArg integer⟩

theorem fix_equation (value : Object) :
    value.fix = eval Source.fixFormals Source.fix (by decide) (fun _ => value) := by
  change value.fix = if ofBool value.numberp = nil then integer 0 else value
  cases h : value.numberp <;> simp [Object.fix, h, ofBool]

private theorem expt_eval (base exponent : Object) :
    eval Source.exptFormals Source.expt (by decide) ![base, exponent] =
      if zip exponent = nil then
        if base.fix.equal (integer 0) = nil then
          if (integer 0).less exponent = nil then
            base.reciprocal.binaryMul (exptAtTwo base (exponent.binaryAdd (integer 1)))
          else base.binaryMul (exptAtTwo base (exponent.binaryAdd (integer (-1))))
        else integer 0
      else integer 1 := rfl

private theorem exptAtTwo_nat (n : Nat) :
    exptAtTwo (integer 2) (integer n) = integer ((2 ^ n : Nat) : Int) := rfl

theorem exptAtTwo_equation (n : Nat) :
    exptAtTwo (integer 2) (integer n) =
      eval Source.exptFormals Source.expt (by decide) ![integer 2, integer n] := by
  cases n with
  | zero => rfl
  | succ n =>
    have positive : (0 : Int) < (n + 1 : Nat) := by omega
    have nz : zip (integer (n + 1 : Nat)) = nil := by
      have ne : integer (n + 1 : Nat) ≠ integer 0 := fun eq =>
        ne_of_gt positive ((integer_eq _ _).mp eq)
      change (integer (n + 1 : Nat)).equal (integer 0) = nil
      simp only [Object.equal, Bool.decide_false ne, ofBool, Bool.false_eq_true, ite_false]
    have base : (integer 2).fix.equal (integer 0) = nil := by decide
    have lt : (integer 0).less (integer (n + 1 : Nat)) = truth := by
      simp [less_integer, ofBool]
    have pred : ((n + 1 : Nat) : Int) + (-1) = n := by omega
    simp only [expt_eval, nz, base, lt, ite_true, ite_eq_right truth_ne_nil, add_integer, pred,
      exptAtTwo_nat, mul_integer, Int.natCast_pow]
    simp [pow_succ, mul_comm]

private theorem integerRange_integerBounds (lower upper : Int) (value : Object) :
    integerRange (integer lower) (integer upper) value =
      ofBool (value.integerValue?.any fun n => decide (lower ≤ n ∧ n < upper)) := by
  cases h : value.integerValue? with
  | none => simp [integerRange, Object.integerp, h, ofBool]
  | some n =>
    rw [(integerValue?_eq_some_iff value n).mp h]
    change integerRange (integer lower) (integer upper) (integer n) =
      ofBool (decide (lower ≤ n ∧ n < upper))
    have intP : (integer n).integerp = true := rfl
    by_cases ok : lower ≤ n
    · have hlt : ¬n < lower := by omega
      simp [integerRange, intP, less_integer, logicalNot, Object.equal, ofBool, hlt, ok]
    · have hlt : n < lower := by omega
      simp [integerRange, intP, less_integer, logicalNot, Object.equal, ofBool, hlt, ok]

private theorem signedByte_eval (width value : Object) :
    eval Source.signedByteFormals Source.signedByte (by decide) ![width, value] =
      if ofBool width.integerp = nil then nil
      else if (integer 0).less width = nil then nil
      else
        let bound := exptAtTwo (integer 2) ((integer (-1)).binaryAdd width)
        integerRange bound.unaryMinus bound value := rfl

theorem signedByte48_equation (value : Object) :
    canonical value = eval Source.signedByteFormals Source.signedByte
      (by decide) ![integer 48, value] := by
  have intP : ofBool (integer 48).integerp = truth := rfl
  have lt : (integer 0).less (integer 48) = truth := by decide
  have pred : (integer (-1)).binaryAdd (integer 48) = integer 47 := add_integer (-1) 48
  have bound : exptAtTwo (integer 2) (integer 47) = integer 140737488355328 := by decide +kernel
  have lower : (integer 140737488355328).unaryMinus = integer (-140737488355328) := by decide +kernel
  simp only [signedByte_eval, intP, lt, ite_eq_right truth_ne_nil, pred, bound, lower,
    integerRange_integerBounds]
  rfl

theorem canonical_eq_truth_iff (value : Object) :
    canonical value = truth ↔ ∃ n : Int, value = integer n ∧ -(2 ^ 47) ≤ n ∧ n < 2 ^ 47 := by
  have h : canonical value = truth ↔ Environment.signedByteP 48 value = true := by
    simp [canonical, ofBool]
  rw [h, Environment.signedByteP_iff]
  simp

theorem add_result_list (mode ip delta state : Object) :
    ∃ flag value, add mode ip delta state = ofList [flag, value] := by
  unfold add
  dsimp only
  (repeat' split) <;> exact ⟨_, _, rfl⟩

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AddIp
