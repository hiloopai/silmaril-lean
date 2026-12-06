module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache

/-- The independent passes agree on every static ID, and every ordered
cache request is supported by an actual source visit. -/
structure Aligned (s : Scope) (vs : List Visit) (e : Eval) (t : Order.Tree) : Prop where
  ids : e.actions.map Prod.fst = t.plan.ids
  origins : ∀ x ∈ t.plan.reads, ReadOrigin s vs x

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ActionCache
