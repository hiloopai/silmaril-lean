module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ProjectedReadBinding

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics
open WritePayload.Semantics (LoadedTy)

/-- The projected Event guard, primitive SSA term and Event rval evaluate in
the same asserted RF valuation. No observed output value is a premise. -/
theorem ReadBinding.realizes {e : Execution} {r : Read} (b : ReadBinding e r)
    (v : Valuation) (h : ReadResult v r) :
    eval v e.ast 40 b.source.guardTerm = some (.bool (v.act (readEvent r).val)) ∧
    eval v e.ast 40 b.primitive.term = some (.loadedInt (ExactRf.Semantics.primitive v r)) ∧
    eval v e.ast 40 b.payload.term = some (.loaded (LoadedTy.int (ExactRf.Semantics.primitive v r))) :=
  readBindingProof b v h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
