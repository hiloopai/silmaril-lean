module

import Silmaril.Computability.UniformHaltingClock.ExponentialTally.Thms

namespace Silmaril.Computability.UniformHaltingClock.ExponentialTally

open PolynomialTally (Scratch)

private def oneStep : Program where
  tm := Turing.idComputer Bool
  finiteAlphabet _ := inferInstanceAs (Fintype Bool)
  inputSymbol := Equiv.refl Bool
  answer _ := true

private def preparedStacks (clock : PolynomialClock) (word : List Bool) :
    Option (List Bool × Nat × List (Scratch Bool)) :=
  let tm := ((preparation false clock).setup oneStep).program.tm
  let rec run (remaining : Nat) (cfg : tm.Cfg) : Option (List Bool × Nat × List (Scratch Bool)) :=
    match cfg.l with
    | some (.inr _) => some (cfg.stk (some (some ())), (cfg.stk (some none)).length, cfg.stk none)
    | _ => match remaining with
      | 0 => none
      | remaining + 1 => (tm.step cfg).bind (run remaining)
  run (preparationTime clock word.length) (Turing.initList tm word)

example : preparedStacks ⟨1, by decide, 1⟩ [false, false, true] = some ([false, false, true], 16, []) := by decide
example : preparedStacks ⟨2, by decide, 0⟩ [] = some ([], 4, []) := by decide
example : preparedStacks ⟨1, by decide, 2⟩ [false] = some ([false], 16, []) := by decide

end Silmaril.Computability.UniformHaltingClock.ExponentialTally
