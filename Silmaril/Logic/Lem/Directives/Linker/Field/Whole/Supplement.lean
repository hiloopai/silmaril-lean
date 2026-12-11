module

public import Silmaril.Logic.Lem.Directives.Linker.Field.Whole.Check
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Adapter
public import Silmaril.Logic.Lem.Indreln.Source.Mapped.Link.Defs

/-! # Field checks alongside nominal recursion and mapped relations -/

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Field.Whole
open Elaboration
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target}

/-- A written nominal step requires a recursive value declaration. -/
theorem Owns.written (want : Key → Bool) : Owns P (Recursion.Nominal.Mutual.Written.rules P t want) := by
  intro _ _ _ _ _ form
  refine ⟨id, fun _ ⟨x, _⟩ => ?_⟩
  obtain ⟨_, eq, _⟩ := x.site; cases eq ▸ form

/-- A mapped installation requires a relation declaration. -/
theorem Owns.mapped (level : String → Nat) : Owns P (Indreln.Source.Mapped.policy t level) := by
  intro _ _ _ _ _ form
  refine ⟨?_, fun _ no => no.elim⟩
  rintro ⟨_, _, _, _, _, _, _, eq, _⟩; cases eq ▸ form

end Silmaril.Logic.Lem.Directives.Linker.Field.Whole
