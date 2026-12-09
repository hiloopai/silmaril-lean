module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Checks
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Client

namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal

open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal.Client
  (initial parentResult childResult adequate interleaved_birth observes_child)
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal.Client
  (table afterInit)
open Entry.Interleaved.FinitePools.Fork

example : Adequacy (table true) (table false) Eq (initial true) (initial false) :=
  adequate

example (side : Bool) :
    ∃ born last, Finite.Steps (table side) (initial side) [0, 1, 1, 2] born ∧
      born.state.heap (2, 0) = some (.integer 23) ∧
      born.threads[0]? = some (.inl (afterInit side)) ∧
      born.threads[3]? = some (.inl (childCode childResult)) ∧
      Finite.Steps (table side) born [3, 2] last ∧
      last.threads[2]? = some (.inr parentResult) ∧ last.threads[3]? = some (.inr childResult) :=
  interleaved_birth side

example :
    ∃ js last, Finite.Steps (table false) (initial false) js last ∧
      last.threads[3]? = some (.inr childResult) :=
  observes_child

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Literal
