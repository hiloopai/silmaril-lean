module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ExactRf.Semantics.Thms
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
  readBindingProof b v h.readValue

/-- Transport the actual Common value assertion to the projected accessors.
The matched assertion and projected syntax are evaluated in one supplied
valuation; neither full RF conclusions nor output-value checks are premises. -/
theorem ReadBinding.realizes_of_clause {e : Execution} {r : Read} (b : ReadBinding e r)
    (c : ExactRf.Capture) (v : Valuation)
    (shape : checkTerm c "rval" (readEvent r) (valueClause r) = true)
    (sat : evalTerm v c "rval" (readEvent r) = some (.bool true)) :
    eval v e.ast 40 b.source.guardTerm = some (.bool (v.act (readEvent r).val)) ∧
    eval v e.ast 40 b.primitive.term = some (.loadedInt (ExactRf.Semantics.primitive v r)) ∧
    eval v e.ast 40 b.payload.term = some (.loaded (LoadedTy.int (ExactRf.Semantics.primitive v r))) :=
  readBindingProof b v (readValue_of_clause c v r shape sat)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
