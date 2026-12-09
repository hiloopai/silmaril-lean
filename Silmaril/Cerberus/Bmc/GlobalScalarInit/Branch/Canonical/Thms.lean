module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.Branch.Canonical.Correctness

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

open Preexec PreexecCat Cat

/-- The CAT inputs depend only on the taken Boolean, not the payload, IDs, or ordinary thread number. -/
theorem Shape.canonical_env (s : Shape) (t : ThreadId) (v : ReadValues) :
    (s.fixed t v).env (canonicalChoices (s.body.taken v)) = canonicalEnv (s.body.taken v) :=
  canonical_envProof s t v

/-- Every admitted six-row shape accepts its canonical choices. Only the two
normalized CAT cases are closed computations; the source value/base checks
are proved parametrically from admission. -/
theorem Shape.canonicalBounded (s : Shape) (t : ThreadId) : s.Bounded t s.canonicalValues s.canonicalWitness :=
  s.canonicalBoundedProof t

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
