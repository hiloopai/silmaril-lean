module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ContinuationFuel

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation

open CoreAdapter

/-- Additional fuel preserves successful evaluation. It may turn a
previously exhausted evaluation into a success. -/
theorem eval_of_le (s : Scope) (p : Path) (body : Body) {n m : Nat} (le : n ≤ m) (e : Eval)
    (h : eval s n p body = some e) : eval s m p body = some e :=
  evalFuelProof s p body le e h

/-- Additional fuel preserves the exact successfully resolved order tree. -/
theorem Order.resolve_of_le (s : Scope) (p : Path) (body : Body) {n m : Nat} (le : n ≤ m) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : Order.resolve s m p body = some t :=
  resolveFuelProof s p body le t h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation
