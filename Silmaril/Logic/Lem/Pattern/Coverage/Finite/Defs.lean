module

public import Silmaril.Logic.Lem.Pattern.Coverage.Thms

/-! # Specializing a finite matrix at any constructor occurrence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Cube

/-- Rows may constrain different occurrences. Each uses the same assignment. -/
def Total (rows : List Cube) : Prop :=
  ∀ bits, ∃ c ∈ rows, c.accepts bits

/-- Specialize one or several columns without losing constraints on the
other columns of the surviving rows. -/
def specialize : Cube → List Cube → List Cube
  | [], cs => cs
  | (p, v) :: rest, cs => specialize rest (cs.filterMap (restrict p v))

end Silmaril.Logic.Lem.Pattern.Cube
