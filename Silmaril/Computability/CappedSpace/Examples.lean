module

public import Silmaril.Computability.CappedSpace.Thms

@[expose] public section

namespace Silmaril.Computability.CappedSpace.Examples

/-- Occupied cells of a unary work buffer and a bit indicating whether it is running. -/
abbrev Config := Nat × Bool

/-- A one-cell buffer grows to two, then clears and halts. An empty running
buffer loops. A halt accepts if the occupied cell count is even. -/
def bufferMachine : Machine Config where
  step
    | (_, false) => none
    | (0, true) => some (0, true)
    | (1, true) => some (2, true)
    | (_ + 2, true) => some (0, false)
  accept config := config.1 % 2 == 0
  space := Prod.fst

private def encode (cap : Nat) (config : {c : Config // bufferMachine.space c ≤ cap}) :
    Fin (2 * (cap + 1)) :=
  ⟨2 * config.val.1 + config.val.2.toNat, by
    have within : config.val.1 ≤ cap := config.property
    have bit : config.val.2.toNat ≤ 1 := by cases config.val.2 <;> decide
    omega⟩

theorem buffer_capBound (cap : Nat) : bufferMachine.CapBound cap (2 * (cap + 1)) := by
  refine ⟨encode cap, ?_⟩
  rintro ⟨⟨left, leftBit⟩, _⟩ ⟨⟨right, rightBit⟩, _⟩ same
  have codes := congrArg Fin.val same
  apply Subtype.ext
  change (left, leftBit) = (right, rightBit)
  cases leftBit <;> cases rightBit <;> simp [encode, Bool.toNat] at codes ⊢ <;> omega

example : bufferMachine.decide 2 6 (1, true) = true := by decide
-- Both endpoints fit cap 1. The intervening two-cell configuration overflows.
example : ¬ ∃ length final, bufferMachine.AcceptingRun 1 length (1, true) final :=
  (Machine.decide_eq_false_iff (buffer_capBound 1)).mp (by decide)
example : bufferMachine.decide 0 2 (1, true) = false := by decide
example : bufferMachine.decide 2 6 (0, true) = false := by decide
example : bufferMachine.decide 1 4 (1, false) = false := by decide

-- An accepting halt at the fuel boundary, including the zero-transition case.
example : bufferMachine.simulate 2 (1, true) 1 = false := by decide
example : bufferMachine.simulate 2 (1, true) 2 = true := by decide
example : bufferMachine.simulate 0 (0, false) 0 = true := by decide
example : bufferMachine.simulate 1 (2, false) 0 = false := by decide

end Silmaril.Computability.CappedSpace.Examples
