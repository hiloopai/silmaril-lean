module

import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Thms
import Silmaril.Logic.Lem.Library.Lists.Sorting.Tests
meta import Silmaril.Logic.Lem.Library.Lists.Sorting.Check.Thms
meta import Silmaril.Logic.Lem.Library.Lists.Sorting.Tests

/-! Check the saved sorting functions after a client imports them. -/

namespace Silmaril.Logic.Lem.Library.Lists.Sorting.Check

private def probe (t : Surface.Target) (edit : String → String) : Option (Bool × Bool) := do
  let files := Sorting.Tests.sources.map fun (name, src) =>
    (name, if name == "sorting.lem" then edit src else src)
  let .ok d := Standard.linkSources t files | none
  let w := d.development.world
  have on : w.rules.isSome := by rw [d.development.files.extension.rules_eq]; rfl
  let f ← Fold.check? w on .left
  let some i := insertion? w on | return (false, false)
  return (true, (sort? w on f i).isSome)

-- The altered definitions link under the same specifications and printer
-- directives. They swap the comparison arguments or ignore the accumulator.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  probe t id == some (true, true) &&
  probe t (·.replace "if cmp x e" "if cmp e x") == some (false, false) &&
  probe t (·.replace "insertBy cmp e l)" "insertBy cmp e [])") == some (true, false)

end Silmaril.Logic.Lem.Library.Lists.Sorting.Check
