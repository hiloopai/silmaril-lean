module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Iris.Defs
public import Iris.ProgramLogic.Adequacy
import Silmaril.Proofs.Semantics.Rust.RustBelt.Operational.Iris

public section

namespace Silmaril.Semantics.Rust.RustBelt.Operational

/-- Iris erased threadpool reachability agrees with the fragment's scheduler. -/
theorem iris_reaches_iff {start finish : Config} :
    FromMathlib.Relation.ReflTransGen Iris.ProgramLogic.Language.ErasedStep start finish ↔
      Reaches start finish :=
  Proofs.Semantics.Rust.RustBelt.Operational.iris_reaches_iff

/-- The fragment's counterpart of `adequate_nonracing` in pinned
[races.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L298).
Iris adequacy at `.NotStuck` implies every reachable threadpool is nonracing.
The λRust heap interpretation of pinned
[adequacy.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/adequacy.v#L7)
and semantic typing remain separate developments. -/
theorem adequate_nonracing {e : Expr} {heap : Heap} {post : Literal → Heap → Prop}
    (adequate : Iris.ProgramLogic.adequate .NotStuck e heap post)
    {reached : Config} (reach : Reaches ([e], heap) reached) :
    NonracingThreadpool reached.1 reached.2 :=
  Proofs.Semantics.Rust.RustBelt.Operational.adequate_nonracing adequate reach

end Silmaril.Semantics.Rust.RustBelt.Operational
