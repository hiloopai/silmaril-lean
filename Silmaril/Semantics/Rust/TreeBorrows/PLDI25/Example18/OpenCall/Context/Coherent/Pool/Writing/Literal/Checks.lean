module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client
  (table initialPool afterInit afterWrite adequate write_during_entry resumes_after_write)

example : Adequacy (table true) (table false) (initialPool true) (initialPool false) :=
  adequate

example (side : Bool) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (table side)) (initialPool side) [0, 1, 1] (afterWrite side) ∧
    (initialPool side).state.heap (2, 0) = some (.integer 7) ∧
    (afterWrite side).state.heap (2, 0) = some (.integer 23) ∧
    (afterWrite side).threads[0]? = some (.inl (afterInit side)) :=
  write_during_entry side

example : ∃ last, Concurrent.PoolSteps (Entry.Scheduled.Step (table true))
    (initialPool true) [0, 1, 1, 0] last :=
  resumes_after_write

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
