module

public import Silmaril.Semantics.Rust.RustBelt.Operational.Defs
import Silmaril.Proofs.Semantics.Rust.RustBelt.Operational.Races

public section

namespace Silmaril.Semantics.Rust.RustBelt.Operational

/-- The resolved-operand counterpart of `safe_nonracing` in pinned
[races.v](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/races.v#L190).
Safety of every schedule rules out conflicting poised accesses at distinct thread positions. -/
theorem safe_nonracing {threads : List Expr} {heap : Heap} (safe : Safe (threads, heap)) :
    NonracingThreadpool threads heap :=
  Proofs.Semantics.Rust.RustBelt.Operational.safe_nonracing safe

/-- Every finite execution from a safe configuration ends in a nonracing threadpool. -/
theorem safe_reachable_nonracing {initial : Config} (safe : Safe initial)
    {reached : Config} (reach : Reaches initial reached) :
    NonracingThreadpool reached.1 reached.2 :=
  Proofs.Semantics.Rust.RustBelt.Operational.safe_reachable_nonracing safe reach

end Silmaril.Semantics.Rust.RustBelt.Operational
