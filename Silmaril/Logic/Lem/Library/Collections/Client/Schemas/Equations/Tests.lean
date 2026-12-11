module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations.Thms
import all Silmaril.Logic.Lem.Library.Collections.Client.Choice.Source
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Source equality, a substituted comparator and a changed operand -/

namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
open scoped Shallow
set_option maxRecDepth 60000
noncomputable section

private def batch := Choice.files.append (lem_files% ["client.lem" =>
  "open import Basic_classes Set Set_extra
val x : nat
let x = choose ({} : set nat)
val other : nat
let other = x
val ignore : nat -> nat -> bool
let ignore a b = true
assert singleton : choose {x} = x
assert alias : choose {x} = other
assert changed : ignore (choose {x}) x
assert arbitrary : choose ({} : set nat) = x"])

private def prepared := Shallow.success
  (Standard.prepare .hol batch.val (profile := Standard.mathematical .hol)) (by lem_rfl)
private def linked := batch.start prepared.val (by lem_rfl)
private def check := prove? linked.development (standard linked)
  (Literals.codec linked.prepared linked.development (.refl _))

example : (check .empty ["Set", "empty_0"]).isSome := by lem_rfl
example : (check .choose ["Client", "singleton"]).isSome := by lem_rfl

-- The other statements are true too. The rule checks for singleton
-- choice, the same term on both sides and a certified equality test.
example : (check .choose ["Client", "alias"]).isNone := by lem_rfl
example : (check .choose ["Client", "changed"]).isNone := by lem_rfl
example : (check .choose ["Client", "arbitrary"]).isNone := by lem_rfl

end
end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Equations
