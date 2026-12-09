module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic.Client
  (table view owners initial transferred adequate child_writes fair_after_birth)
open Entry.Interleaved.FinitePools.Fork

example : Adequacy table table Eq (initial true) (initial false) :=
  adequate

example :
    ∃ born s',
      Finite.Steps table (initial false) [1] born ∧
      Concurrent.PoolSteps (Entry.Scheduled.Step table) born [2, 2] s' ∧
      LocalByte view transferred 2 1 0 (.integer 23) s'.state ∧
      LocalByte view transferred 1 2 1 (.integer 8) s'.state ∧
      StateRel Eq view owners (initial true).state s'.state ∧ Source.StateWF s'.state ∧
      s'.threads[2]? = some (.inr (.val [.integer 47])) :=
  child_writes

example :
    (∃ run : Fair.Run table (initial true), run.Fair ∧ 2 ∈ run.schedule 1) ∧
      (∃ run : Fair.Run table (initial false), run.Fair) :=
  fair_after_birth

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Dynamic
