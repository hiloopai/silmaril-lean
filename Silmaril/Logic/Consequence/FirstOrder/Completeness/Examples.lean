module

import Silmaril.Logic.Consequence.FirstOrder.Completeness.Thms
meta import Lean.Util.CollectAxioms

namespace Silmaril.Consequence.FirstOrder.ND

open Silmaril.Logic.Institution.Examples.UFOL

/-- The order signature has just one constant. -/
example : treeDerives orderSig orderTheory succIrrefl := by
  have : Nonempty (orderSig.Op 0) := ⟨⟨"zero", rfl⟩⟩
  rw [treeDerives_eq_consequence]
  exact orderTheory_entails_succIrrefl

/-- No closed terms are available to the checker over this signature. -/
private abbrev bare : Signature := ⟨fun _ => Empty, fun _ => Empty⟩

example : consequence bare [] (.not (.all (.not .tt))) ∧
    ¬ treeDerives bare [] (.not (.all (.not .tt))) :=
  ⟨fun M _ hn => hn M.nonempty.some trivial, cannot_instantiate⟩

run_elab do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``derives_iff_validIn, ``countermodel, ``treeDerives_eq_consequence_iff] do
    for ax in ← Lean.collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Consequence.FirstOrder.ND
