module

public import Silmaril.Automata.Cellular.Elementary.Defs

public section

namespace Silmaril.Proofs.Automata.Cellular.Elementary

open Silmaril.Automata.Cellular.Elementary
open Silmaril.Semantics.Cellular

private theorem neighborhoodIndex_bits : ∀ i : Fin 8,
    neighborhoodIndex (i.val.testBit 2) (i.val.testBit 1) (i.val.testBit 0) = i := by
  decide

private theorem ruleNumber_testBit (rule : LocalRule) (i : Fin 8) :
    (ruleNumber rule).val.testBit i.val =
      rule (i.val.testBit 2) (i.val.testBit 1) (i.val.testBit 0) := by
  let bits := List.ofFn fun j : Fin 8 =>
    rule (j.val.testBit 2) (j.val.testBit 1) (j.val.testBit 0)
  change ((BitVec.ofBoolListLE bits).cast List.length_ofFn).getLsbD i.val = _
  have hi : i.val < bits.length := by simp [bits]
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_ofFn hi

theorem ruleNumber_localRule (number : RuleNumber) : ruleNumber (localRule number) = number := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [ruleNumber_testBit (localRule number) ⟨i, hi⟩]
    simp only [localRule, neighborhoodIndex_bits ⟨i, hi⟩]
  · have hp : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (ruleNumber (localRule number)).isLt hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le number.isLt hp)]

theorem localRule_ruleNumber (rule : LocalRule) : localRule (ruleNumber rule) = rule := by
  funext left center right
  simp only [localRule, ruleNumber_testBit]
  cases left <;> cases center <;> cases right <;> rfl

theorem evolve_add (rule : LocalRule) (m n : Nat) (config : Config) :
    evolve rule (m + n) config = evolve rule n (evolve rule m config) := by
  induction m generalizing config with
  | zero => simp [RadiusOne.evolve]
  | succ m ih => simpa only [Nat.succ_add, RadiusOne.evolve] using ih (step rule config)

theorem evolve_eq_of_agree (rule : LocalRule) (time : Nat) (a b : Config) (site : Int)
    (agree : ∀ j, site - (time : Int) ≤ j → j ≤ site + (time : Int) → a j = b j) :
    evolve rule time a site = evolve rule time b site := by
  induction time generalizing a b with
  | zero => exact agree site (by omega) (by omega)
  | succ time ih =>
    apply ih
    intro j lo hi
    simp only [RadiusOne.step]
    rw [agree (j - 1) (by omega) (by omega), agree j (by omega) (by omega),
      agree (j + 1) (by omega) (by omega)]

theorem stepWindow_length (rule : LocalRule) (cells : List Bool) :
    (stepWindow rule cells).length = cells.length - 2 := by
  induction cells with
  | nil => rfl
  | cons left tail ih =>
    cases tail with
    | nil => rfl
    | cons center tail =>
      cases tail with
      | nil => rfl
      | cons right rest =>
        simp only [stepWindow, List.length_cons] at *
        omega

theorem evolveWindow_length (rule : LocalRule) (time : Nat) (cells : List Bool) :
    (evolveWindow rule time cells).length = cells.length - 2 * time := by
  induction time generalizing cells with
  | zero => simp [evolveWindow]
  | succ time ih =>
    rw [evolveWindow, ih, stepWindow_length]
    omega

theorem stepWindow_window (rule : LocalRule) (config : Config) (left : Int) (width : Nat) :
    stepWindow rule (window config left (width + 2)) =
      window (step rule config) (left + 1) width := by
  induction width generalizing left with
  | zero => rfl
  | succ width ih =>
    change rule (config left) (config (left + 1)) (config (left + 1 + 1)) ::
        stepWindow rule (window config (left + 1) (width + 2)) =
      step rule config (left + 1) :: window (step rule config) (left + 1 + 1) width
    rw [ih]
    simp only [RadiusOne.step, show left + 1 - 1 = left by omega]

theorem evolveWindow_window (rule : LocalRule) (time : Nat) (config : Config)
    (left : Int) (width : Nat) :
    evolveWindow rule time (window config left (width + 2 * time)) =
      window (evolve rule time config) (left + (time : Int)) width := by
  induction time generalizing config left with
  | zero => simp [evolveWindow, RadiusOne.evolve]
  | succ time ih =>
    rw [show width + 2 * (time + 1) = width + 2 * time + 2 by omega,
      evolveWindow, stepWindow_window, ih,
      show evolve rule (time + 1) config = evolve rule time (step rule config) by rfl]
    congr 1
    omega

end Silmaril.Proofs.Automata.Cellular.Elementary
