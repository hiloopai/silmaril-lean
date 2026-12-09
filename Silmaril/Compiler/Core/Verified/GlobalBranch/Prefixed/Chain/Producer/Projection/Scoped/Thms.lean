module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.ScopedProjection

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped

open Preexec.ActionMap.Writes

/-- Final role bindings are derived from the initializer installation and
reader promotions on the independently derived child cache. This includes
all static reader entries, not just those whose guard evaluates to true. -/
theorem Origin.finalRoles {p fuel source} {a : Inputs} {o : Result p fuel source} (h : Origin a o)
    {i j : Nat} (hi : a.globalEmit (Stage.path .create) = some i) (hj : a.globalEmit (Stage.path .store) = some j)
    : roles o.finalMap i = some ⟨i,-1⟩ ∧ roles o.finalMap j = some ⟨j,0⟩ ∧
    ∀ id ∈ o.reader.ids, roles o.finalMap id = some ⟨id,0⟩ :=
  finalRolesProof h hi hj

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped
