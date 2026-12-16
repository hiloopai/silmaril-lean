module

public import Silmaril.SSA.PrimitiveExchange.Thms
public import Silmaril.SSA.FixIgnores.Thms

/-! Neel Krishnaswami's λ_lab with assertions, theory §0.2 item 5.
An imprecise part of an integer resource. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ResourceLaws.Balance

open Ref PrimitiveExchange

/-- Removing zero and refilling one is always possible. Removing one is also possible. -/
def part : Assn model [] :=
  ⟨fun _ => {w | w.balance = 0 ∨ w.balance = 1}, fun _ _ _ h => h⟩

/-- Havoc once, then return unit with unconstrained final balance. -/
def once : RTm model [] (.arr .unit) .reg := RTm.havoc part (RTm.exit .unit)

end SSA.ResourceLaws.Balance
