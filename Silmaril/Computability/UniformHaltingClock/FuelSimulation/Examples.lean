module

import Silmaril.Computability.UniformHaltingClock.FuelSimulation.Thms

namespace Silmaril.Computability.UniformHaltingClock.FuelSimulation

/-- Read the first bit in one transition and halt in the next. -/
private def readBit : Program where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := Bool
    initialState := false
    m := fun
      | false => .pop () (fun _ bit => bit.getD false) (.goto fun _ => true)
      | true => .halt }
  finiteAlphabet _ := inferInstance
  inputSymbol := Equiv.refl Bool
  answer := id

/-- `some none` means a terminal timeout. The outer `none` means the two-step
observation failed to reach a terminal configuration. -/
private def observeAfterTwo (bit : Bool) (ticks : List Unit) : Option (Option Bool) := do
  let target := (program readBit).tm
  let ready := embed readBit (Turing.initList readBit.tm [bit]) ticks
  let next ← target.step ready
  let final ← target.step next
  if (target.step final).isNone then some (result readBit final.var) else none

example : observeAfterTwo true [(), ()] = some (some true) := rfl
example : observeAfterTwo false [(), ()] = some (some false) := rfl
example : observeAfterTwo true [()] = some none := rfl

example :
    let ready := embed readBit (Turing.initList readBit.tm [true]) []
    ((program readBit).tm.step ready).bind (fun final =>
      if ((program readBit).tm.step final).isNone then some (result readBit final.var) else none) =
        some none := rfl

example :
    let terminal : readBit.tm.Cfg := ⟨none, false, fun _ => []⟩
    let ready := embed readBit terminal []
    (program readBit).tm.step ready = none ∧ result readBit ready.var = some false :=
  ⟨rfl, rfl⟩

end Silmaril.Computability.UniformHaltingClock.FuelSimulation
