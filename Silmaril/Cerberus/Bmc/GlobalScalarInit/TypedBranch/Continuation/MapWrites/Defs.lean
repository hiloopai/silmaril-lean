module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order.Defs
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.Order (Tree)
open Preexec.ActionMap.Writes (Entry Read install run)

/-- First writes come from resolved singleton leaf emissions, not the
order plan or guarded output list. Even inactive leaves are written. -/
@[expose] def first (tid : Int) : Tree → List Entry
  | .silent => []
  | .leaf i pos => [⟨⟨i,tid⟩,pos⟩]
  | .join l r | .seq _ _ _ l r => first tid l ++ first tid r

/-- Sequence reads follow child visits in the pinned order. A weak
sequence reads both children but performs no promotion. -/
@[expose] def reads : Tree → List Read
  | .silent | .leaf .. => []
  | .join l r => reads l ++ reads r
  | .seq mode lu ru l r => reads l ++ reads r ++ [⟨lu,ru,match mode with | .strong => true | .weak => false⟩]

/-- Checked single-thread reader replay relative to the earlier global
map. Freshness within the reader is needed to join each emitted leaf to
its own write. Disjointness from earlier tracked roles is separate. -/
@[expose] def replay (tid : Int) (cache : Order.Cache) (base : Preexec.ActionMap.Writes.Map)
    (t : Tree) : Option Preexec.ActionMap.Writes.Map :=
  if t.plan.ids.Nodup then run cache (install base (first tid t)) (reads t) else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites
