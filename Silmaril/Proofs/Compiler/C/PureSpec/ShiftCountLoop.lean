module

public import Silmaril.Compiler.C.PureSpec.ShiftCountLoop.Defs
import Silmaril.Prelude.ShiftCount.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Compiler.C.PureSpec.ShiftCountLoop

open Silmaril.Compiler.C.PureSpec
open Silmaril.Compiler.C.PureSpec.ShiftCountLoop
open Silmaril.Compile.C.Sem

theorem runFrom_eq (p : Program) (fuel v : Nat) (i : Int)
    (steps : p.increments v < fuel) (nonneg : 0 ≤ i)
    (fits : i + (p.increments v : Int) < 2^31) :
    p.runFrom fuel v i = .ok (i + (p.increments v : Int)) := by
  induction fuel generalizing v i with
  | zero => omega
  | succ fuel ih =>
    have shift : p.shift < 64 := by
      have h := p.shiftMinusOne.isLt
      unfold Program.shift
      omega
    have cshift : C0.arith .shr 8 false (v : Int) (p.shift : Int) =
        .ok ((v / p.radix : Nat) : Int) := by
      have valid : 0 ≤ (p.shift : Int) ∧ (p.shift : Int) < 8 * ((8 : Nat) : Int) := by omega
      simp only [C0.arith, valid]
      change Except.ok ((v : Int) / 2 ^ p.shift) = Except.ok ((v / p.radix : Nat) : Int)
      rw [Int.natCast_ediv]
      change Except.ok ((v : Int) / (2 : Int) ^ p.shift) =
        Except.ok ((v : Int) / ((2 ^ p.shift : Nat) : Int))
      rw [Int.natCast_pow]
      rfl
    rw [Program.runFrom, cshift]
    change (if ((v / p.radix : Nat) : Int) = 0 then .ok i
      else (C0.arith .add 4 true i 1).bind (p.runFrom fuel ((v / p.radix : Nat) : Int))) = _
    have eqn : p.increments v = if v / p.radix = 0 then 0 else 1 + p.increments (v / p.radix) :=
      Prelude.ShiftCount.increments_eq p.shiftMinusOne v
    rw [eqn] at steps fits ⊢
    by_cases z : v / p.radix = 0
    · simp [z]
    · simp only [z, ite_false, Int.natCast_eq_zero] at steps fits ⊢
      have count : i + (1 + p.increments (v / p.radix) : Nat) =
          (i + 1) + (p.increments (v / p.radix) : Int) := by omega
      rw [count] at fits ⊢
      have add : C0.arith .add 4 true i 1 = .ok (i + 1) := by
        change (if decide (-(2^31 : Int) ≤ i + 1 ∧ i + 1 < 2^31) then
          .ok (i + 1) else C0.ub "signed integer overflow") = _
        simp only [decide_eq_true_eq, ite_eq_left (show -(2^31 : Int) ≤ i + 1 ∧ i + 1 < 2^31 by omega)]
      rw [add]
      exact ih (v / p.radix) (i + 1) (by omega) (by omega) fits

end Silmaril.Proofs.Compiler.C.PureSpec.ShiftCountLoop
