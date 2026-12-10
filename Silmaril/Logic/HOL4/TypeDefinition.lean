module

public import Silmaril.Logic.HOL4.TypeDefinition.Thms

namespace Silmaril.Logic.HOL4

/-- Check a concrete ground declaration. Supply the parent scheme
freshness proof, then prove admissibility in the intended theory. -/
scoped macro "hol4_type%[" thy:str "$" key:str ", " rep:str ", " abs:str
    " using " old:term " := " p:term "]" : term =>
  `((TypeDefinition.check ⟨$thy, $key⟩ $old $p $rep $abs).get (by decide))

end Silmaril.Logic.HOL4
