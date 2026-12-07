module

public import Silmaril.Computability.BusyBeaver.ZFC.Code.Scope.Defs
public import Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Thms
import Silmaril.Computability.BusyBeaver.Partrec.Explicit.Thms
import all Silmaril.Logic.Halting.ZFC.Certificates.Godel.Effective.Formula.Defs
import Mathlib.Tactic.IntervalCases

public section

namespace Silmaril.Proofs.Computability.BusyBeaver.ZFC.ScopeCode

open Nat.Partrec (Code)
open Silmaril.Computability.BusyBeaver.PartrecCode
open Silmaril.Computability.BusyBeaver.ZFC.ScopeCode
open Silmaril.Logic.Halting.ZFC.Certificates.Godel

private theorem const_eval (k x : Nat) : (Code.const k).eval x = Part.some k := Code.eval_const k x

private theorem tag_eval (x : Nat) : tag.eval x = Part.some (x.unpair.1 % 32) := by
  rw [tag, comp_eval left_eval (comp_eval divMod32_eval left_eval)]; simp

private theorem payload_eval (x : Nat) : payload.eval x = Part.some (x.unpair.1 / 32) := by
  rw [payload, comp_eval right_eval (comp_eval divMod32_eval left_eval)]; simp

private theorem first_eval (x : Nat) : first.eval x = Part.some (x.unpair.1 / 32).unpair.1 :=
  comp_eval left_eval payload_eval x

private theorem second_eval (x : Nat) : second.eval x = Part.some (x.unpair.1 / 32).unpair.2 :=
  comp_eval right_eval payload_eval x

private theorem tagIs_eval (k x : Nat) : (tagIs k).eval x =
    Part.some ((x.unpair.1 % 32 - k) + (k - x.unpair.1 % 32)) := by
  rw [tagIs, call₂_eval dist_eval tag_eval (const_eval k)]; simp

private theorem max_eval {ca cb : Code} {a b : Nat → Nat} (ha : ∀ x, ca.eval x = Part.some (a x))
    (hb : ∀ x, cb.eval x = Part.some (b x)) (x : Nat) :
    (maxOf ca cb).eval x = Part.some (a x + (b x - a x)) := by
  rw [maxOf, call₂_eval add_eval' ha (call₂_eval sub_eval' hb ha)]; simp

private theorem child_eval {cc : Code} {c : Nat → Nat} (hc : ∀ x, cc.eval x = Part.some (c x))
    (x : Nat) : (child cc).eval x = Part.some (if x.unpair.1 - c x = 0 then 0 else
      (dropFn x.unpair.2 (x.unpair.1 - 1 - c x)).unpair.1) := by
  rw [child, ifZero_eval (call₂_eval sub_eval' left_eval hc) zero_eval
    (comp_eval stackGet_eval (pair_eval right_eval (pair_eval left_eval hc)))]
  simp

set_option maxHeartbeats 1000000 in
theorem requiredScope_eval (code : Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.ScopeCode.requiredScope.eval code =
      Part.some (Encodable.encode (Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope code)) := by
  have bot := ifZero_eval payload_eval (const_eval 1) zero_eval
  have atom := comp_eval succ_eval (comp_eval succ_eval (max_eval first_eval second_eval))
  have unary := child_eval payload_eval
  have left := child_eval first_eval
  have right := child_eval second_eval
  have binary := ifZero_eval left zero_eval (ifZero_eval right zero_eval (max_eval left right))
  have binder := ifZero_eval unary zero_eval
    (ifZero_eval (comp_eval pred_eval unary) (const_eval 1) (comp_eval pred_eval unary))
  have hstep := fun x => ifZero_eval (tagIs_eval 1) bot (ifZero_eval (tagIs_eval 2) atom
    (ifZero_eval (tagIs_eval 3) atom (ifZero_eval (tagIs_eval 4) unary
    (ifZero_eval (tagIs_eval 5) binary (ifZero_eval (tagIs_eval 6) binary
    (ifZero_eval (tagIs_eval 7) binary (ifZero_eval (tagIs_eval 8) binary
    (ifZero_eval (tagIs_eval 9) binder (ifZero_eval (tagIs_eval 10) binder zero_eval))))))))) x
  refine strongRec_eval (cg := step) hstep
    (f := fun n => Encodable.encode (Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope n)) ?_ code
  intro n
  have childEq : ∀ c, (if n - c = 0 then 0 else
      (dropFn (stackFn (fun n => Encodable.encode (Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope n)) n) (n - 1 - c)).unpair.1) =
      Encodable.encode (if c < n then Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope c else none) := by
    intro c
    by_cases h : c < n
    · have h' : n - c ≠ 0 := by omega
      simp only [h', h, ite_false, ite_true, dropFn_stackFn _ h]
    · have h' : n - c = 0 := by omega
      simp only [h', h, ite_true, ite_false]
      rfl
  simp only [Nat.unpair_pair, childEq]
  rw [Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope]
  simp only [dite_eq_ite]
  simp only [scopeStep]
  generalize hA : (if n / 32 < n then Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope (n / 32) else none) = A
  generalize hB : (if (n / 32).unpair.1 < n then Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope (n / 32).unpair.1 else none) = B
  generalize hC : (if (n / 32).unpair.2 < n then Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope (n / 32).unpair.2 else none) = C
  have tagBound : n % 32 < 32 := Nat.mod_lt _ (by decide)
  generalize n % 32 = t at tagBound ⊢
  generalize n / 32 = P
  interval_cases t
  all_goals
    cases A <;> cases B <;> cases C <;> by_cases hP : P = 0 <;>
      simp [hP] <;> first | omega | (split <;> omega)

theorem wellScoped_eval (scope code : Nat) :
    Silmaril.Computability.BusyBeaver.ZFC.ScopeCode.wellScoped.eval (Nat.pair scope code) =
      Part.some (if formulaWellScoped scope code then 0 else 1) := by
  have r := comp_eval requiredScope_eval right_eval
  rw [Silmaril.Computability.BusyBeaver.ZFC.ScopeCode.wellScoped, ifZero_eval r (const_eval 1)
    (ifZero_eval (call₂_eval sub_eval' r (comp_eval succ_eval left_eval)) zero_eval (const_eval 1))]
  simp only [Nat.unpair_pair, formulaWellScoped]
  clear r
  rcases Option.eq_none_or_eq_some
    (Silmaril.Logic.Halting.ZFC.Certificates.Godel.requiredScope code) with h | ⟨k, h⟩
  · simp [h]
  · by_cases hk : k ≤ scope
    · simp [h, hk]
    · simp [h, hk]; omega

end Silmaril.Proofs.Computability.BusyBeaver.ZFC.ScopeCode
