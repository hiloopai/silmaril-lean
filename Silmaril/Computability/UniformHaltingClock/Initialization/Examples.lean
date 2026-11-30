module

import Silmaril.Computability.UniformHaltingClock.Initialization.Thms
import Silmaril.Computability.UniformHaltingClock.Thms

namespace Silmaril.Computability.UniformHaltingClock.Initialization

private def oneStep : Program where
  tm := Turing.idComputer Bool
  finiteAlphabet _ := inferInstanceAs (Fintype Bool)
  inputSymbol := Equiv.refl Bool
  answer _ := true

private def afterSteps {State : Type} (step : State → Option State) : Nat → State → Option State
  | 0, state => some state
  | n + 1, state => (step state).bind (afterSteps step n)

/-- Read the three stacks at the simulation entry after preparing a word. -/
private def preparedStacks (word : List Bool) : Option (List Bool × Nat × List Bool) := do
  let tm := (linearSetup oneStep).program.tm
  let ready ← afterSteps tm.step (2 * (word.length + 1)) (Turing.initList tm word)
  if (ready.l.map (Sum.elim (fun _ => false) (fun _ => true))) = some true then
    some (ready.stk (some (some ())), (ready.stk (some none)).length, ready.stk none)
  else none

-- Without the second pass this input would either be empty or in reverse order.
example : preparedStacks [false, false, true] = some ([false, false, true], 4, []) := rfl
example : preparedStacks [] = some ([], 1, []) := rfl

example (source : Program) (encoding : InputEncoding) (language : Nat → Prop)
    (recognizes : (inputFamily encoding language).Recognizes (source.machine encoding).haltCost)
    (within : (inputFamily encoding language).BoundedBy (source.machine encoding).haltCost
      (ClockKind.polynomial.budget linearClock)) :
    HasTimeDecider .polynomial encoding language :=
  hasTimeDecider_of_clockedSimulation (compileLinear source encoding) recognizes within

end Silmaril.Computability.UniformHaltingClock.Initialization
