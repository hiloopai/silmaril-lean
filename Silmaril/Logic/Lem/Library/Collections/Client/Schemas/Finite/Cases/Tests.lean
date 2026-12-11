module

import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases.Thms
import all Silmaril.Logic.Lem.Library.Collections.Client.SetPatterns
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Discharging a parsed pattern without evaluating classical case analysis -/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def read {t ss} (d : Standard.Linked t ss) (fuel : Nat) :=
  let h := d.development.files.extension.types_eq.symm ▸ d.prepared.carriers
  (decide? d.development (standard d) (.refl _) h [] fuel ["Set","set_patterns_0"]).map (·.2.val)

private def sign := read (SetPatterns.linked .isabelle (.inr rfl))

example : sign 4 = some true := by lem_rfl
example : sign 0 = none := by lem_rfl

example (e : Nat) (f : Nat → Nat) (y : Nat) :
    Sets.cases {a | a ∈ [3,3,3]} e f y = f 3 := by
  rw [dispatch_eq (Enumeration.dedup_enumerates [3,3,3])]
  rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Cases
