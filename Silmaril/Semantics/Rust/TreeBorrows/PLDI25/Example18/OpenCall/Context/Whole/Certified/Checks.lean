module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
  (installNested answer nested_context nested_coherent_context observes_answer)

/-- The wrapper and nested helpers work with unrelated ambient table entries. -/
example (target source : OpenCall.Program) : Adequacy (installNested target true) (installNested source false) :=
  nested_context target source

/-- The same finite client supplies a coherent singleton witness from empty main. -/
example (target source : OpenCall.Program) :
    Coherent.Adequacy (installNested target true) (installNested source false) :=
  nested_coherent_context target source

/-- The physical nested calls and the observation wrapper both execute from literal empty main. -/
example (target source : OpenCall.Program) :
    ∃ targetSchedule sourceSchedule lastT lastS,
      Concurrent.PoolSteps (Entry.Scheduled.Step (installNested target true)) EmptyMain.start targetSchedule lastT ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step (installNested source false)) EmptyMain.start sourceSchedule lastS ∧
      lastT.threads[0]? = some (.inr answer) ∧ lastS.threads[0]? = some (.inr answer) :=
  observes_answer target source

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
