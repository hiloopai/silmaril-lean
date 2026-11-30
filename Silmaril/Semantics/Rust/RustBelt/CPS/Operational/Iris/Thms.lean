module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Defs

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Iris

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

/-- Iris's generated primitive relation agrees exactly with the CPS contextual relation. -/
theorem iris_primStep_iff {e result : Expr} {heap next : Heap} {children : List Expr}
    {obs : List Empty} :
    Iris.ProgramLogic.PrimStep.primStep (e, heap) obs (result, next, children) ↔
      obs = [] ∧ ContextStep e heap result next children :=
  Proofs.Semantics.Rust.RustBelt.CPS.iris_primStep_iff

/-- The explicit fault from CAS is stuck in any context. -/
theorem iris_stuck_fill (context : Context) (heap : Heap) :
    Iris.ProgramLogic.PrimStep.Stuck (context.fill Expr.stuck, heap) :=
  Proofs.Semantics.Rust.RustBelt.CPS.iris_stuck_fill context heap

end Silmaril.Semantics.Rust.RustBelt.CPS
