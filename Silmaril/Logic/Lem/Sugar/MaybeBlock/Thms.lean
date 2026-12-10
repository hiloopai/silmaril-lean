module

public import Silmaril.Logic.Lem.Sugar.MaybeBlock.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A reached pattern and an intentionally unmatched case -/

public section
namespace Silmaril.Logic.Lem.Sugar.MaybeBlock
open scoped Silmaril.Logic.Lem.Shallow

variable (choose : (A : HOL.Pointed) → A.carrier)

/-- The full ascribed source body checks under the declared option
operations and gives this value for every interpretation of the miss. -/
theorem verified : value choose = some (1, 1, 1) := by lem_rfl

/-- The refutable Boolean pattern in the second file cannot match.
The completion applies to the option, independently of its payload. -/
theorem onMismatch : missed choose = choose ⟨Option (Nat × Nat × Nat), none⟩ := by lem_rfl

end Silmaril.Logic.Lem.Sugar.MaybeBlock
