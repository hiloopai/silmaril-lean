module

public import Silmaril.SSA.HavocDerivations.Allocation.Thms
public import Silmaril.SSA.HavocDerivations.Boundary.Thms
public import Silmaril.SSA.HavocDerivations.Empty.Thms
public import Silmaril.SSA.HavocDerivations.Free.Thms
public import Silmaril.SSA.HavocDerivations.Read.Thms
public import Silmaril.SSA.HavocDerivations.Unknown.Thms
public import Silmaril.SSA.HavocDerivations.Write.Thms
public import Silmaril.SSA.ContextsComparison.FreeGuard.Thms
import Silmaril.Proofs.SSA.HavocDerivations.Witness

/-! # Deriving guarded action and havoc laws in Neel Krishnaswami's concurrent SSA

See the [comparison](../../../docs/projects/compilers/ssa-v2/comparisons/havoc-derivations.md)
for the rule table, proof scope and open cases. -/

public section

namespace SSA.HavocDerivations

open Ref SSA.Std ContextsComparison

open FreeGuard in
/-- On the exact input where exchange is underivable, absorption is
derivable in the original signature, for either flag. -/
theorem repeated (b : Bool) :
    CDer (specs ℕ) (eff ℕ) (ax ℕ)
      (.eqReg b target (CTm.havoc footprint freeFirst) freeFirst FreeGuard.input) :=
  Proofs.repeated b

end SSA.HavocDerivations
