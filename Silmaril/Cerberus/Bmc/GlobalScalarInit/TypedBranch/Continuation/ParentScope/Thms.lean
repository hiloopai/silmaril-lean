module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ParentScope

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope

open CoreAdapter

/-- Successful order resolution excludes spawning in every visited child,
including effect inline expansions and static alternatives. -/
theorem no_spawns (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : spawns s n p body = some [] :=
  noSpawnProof s n p body t h

/-- The checked scalar initializer consists entirely of local operations. -/
theorem initializer_no_spawns (s : Scope) (g : Syntax) : spawns s 6 [] g.body = some [] :=
  initializerNoSpawnProof s g

/-- The current thread, thread supply and parent map are all unchanged
from initialization up to projection in the admitted scope. -/
theorem check_of_resolve (g : Syntax) (s : Scope) (n : Nat) (p : Path) (body : Body) (t : Order.Tree)
    (h : Order.resolve s n p body = some t) : check g s n p body = some initial :=
  checkProof g s n p body t h

/-- With the established initial parent map, projection cannot emit `asw`,
regardless of the raw candidate order or thread partition. -/
theorem empty_asw (m : Preexec.ActionMap.Table) (tid : Int)
    (input : Preexec.ActionMap.Input) (out : Preexec.ActionMap.Projected)
    (h : Preexec.ActionMap.project m initial.parents tid input.actions input.prod input.deps = some out) :
    out.asw = [] :=
  emptyAswProof m tid input out h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.ParentScope
