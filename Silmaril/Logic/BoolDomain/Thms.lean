module

public import Silmaril.Logic.BoolDomain.Defs
import Silmaril.Proofs.Logic.BoolDomain.Coverage

public section
namespace Silmaril.Logic

/-- Every assignment on the chosen finite carrier occurs in the list. -/
theorem mem_boolDomain {k : Nat} (v : Fin k → Bool) : v ∈ boolDomain k :=
  Proofs.Logic.BoolDomain.mem_boolDomain v

/-- No coordinates still leaves one Boolean assignment. -/
theorem boolDomain_zero : boolDomain 0 = [Fin.elim0] := rfl

end Silmaril.Logic
