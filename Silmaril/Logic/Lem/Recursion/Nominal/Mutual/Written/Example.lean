module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Linked
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Example
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # All-input equations at a signed mutual declaration with a changing argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
open Elaboration
open scoped Shallow
set_option maxRecDepth 64000

variable (isa : Bool)
def checked := Mutual.Example.inputs.link _ _ (adapter (Mutual.Example.prepared isa)).hooks
  (by cases isa <;> lem_rfl)

def visit := (site? (checked isa).development ["Check","visit"]).get (by cases isa <;> lem_rfl)

/-- Includes the reverse-declared `free` and both original branches.
No map, library axioms or assumption about a returned value. -/
theorem equations : Nonempty (Solution (visit isa) (Mutual.Example.prepared isa).groups) :=
  linked (visit isa) (.adapter _)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Example
