module

import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Thms

namespace Silmaril.Computability.UniformHaltingClock.PolynomialTally

private def oneStep : Program where
  tm := Turing.idComputer Bool
  finiteAlphabet _ := inferInstanceAs (Fintype Bool)
  inputSymbol := Equiv.refl Bool
  answer _ := true

private def preparedStacks (coefficient degree : Nat) (word : List Bool) :
    Option (List Bool × Nat × List (Scratch Bool)) :=
  let tm := (setup oneStep coefficient degree).program.tm
  let rec run (remaining : Nat) (cfg : tm.Cfg) : Option (List Bool × Nat × List (Scratch Bool)) :=
    match cfg.l with
    | some (.inr _) => some (cfg.stk (some (some ())), (cfg.stk (some none)).length, cfg.stk none)
    | _ => match remaining with
      | 0 => none
      | remaining + 1 => (tm.step cfg).bind (run remaining)
  run (preparationBound degree word.length (coefficient * (word.length + 1) ^ degree))
    (Turing.initList tm word)

example : preparedStacks 2 2 [false, false, true] = some ([false, false, true], 32, []) := by decide
example : preparedStacks 3 0 [true, false] = some ([true, false], 3, []) := by decide
example : preparedStacks 2 3 [] = some ([], 2, []) := by decide
example : preparedStacks 1 3 [true] = some ([true], 8, []) := by decide

end Silmaril.Computability.UniformHaltingClock.PolynomialTally
