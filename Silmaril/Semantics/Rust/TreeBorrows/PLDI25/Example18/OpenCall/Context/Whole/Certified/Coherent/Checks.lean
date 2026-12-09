module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Recursive

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Recursive
  (program recursive_adequacy recursive_divergence)

/-- A local divergent g contract composes with the real entry and caller. -/
example : Adequacy (program true) (program false) := recursive_adequacy

/-- Both literal empty-main singleton pools have actual fair infinite runs. -/
example :
    Concurrent.FairDiverges (Entry.Scheduled.Step (program true)) EmptyMain.start ∧
    Concurrent.FairDiverges (Entry.Scheduled.Step (program false)) EmptyMain.start :=
  recursive_divergence

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
