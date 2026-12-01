module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open PhaseScheduler (Model)
open Callee.Read.Scoped.Protected.Nested (Scope)
open Callee.Read.Scoped.Protected.Stack (Held)
open Fork.Family.Spin.Tree.ProtectedBridge (AtCaller ReplayNoFork)

/-- Slot zero of the two original pools carries the finite CPS phase. -/
abbrev At (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) :=
  AtCaller (Phase m plan reads)

abbrev AtPrefix (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop) (remaining : Nat) :=
  AtCaller (PrefixPairFor m (Phase m plan reads) remaining)

/-- The growing runtime's safety projection needs this at the current
physical source pool. It quantifies over ordinary singleton replays. -/
abbrev OrdinaryReplay (m : Model) (s : Pool) :=
  ∀ thread, s.threads[0]? = some thread → ReplayNoFork m.sourceProgram (thread, s.state)

/-- A fixed slot-zero close redex with three live scopes. Slot one
spawns a child, writes its leased byte, and leaves the close to slot zero. -/
abbrev ThreeScopePeerClose (m : Model) (plan : List ScopeSite) (reads : Sparse.Place → Prop)
    (inner middle outer : Scope) (t s : Sparse.State) (p : Sparse.Place) (v w : Sparse.Scalar) :=
  let closeT := Source.fill (frames [middle, outer] m.restFT) (closeWith (.val [.callId inner.call]))
  let closeS := Source.fill (frames [middle, outer] m.restFS) (closeWith (.val [.callId inner.call]))
  ∃ startT startS bornT bornS writtenT writtenS nextT nextS,
    startT.state = t ∧ startS.state = s ∧
    startT.threads[0]? = some (.inl closeT) ∧ startS.threads[0]? = some (.inl closeS) ∧
    Fork.Step m.targetProgram startT 1 [.val []] bornT ∧
    Fork.Step m.sourceProgram startS 1 [.val []] bornS ∧
    At m plan reads bornT bornS ∧ Held m [inner, middle, outer] bornT.state bornS.state ∧
    Fork.Finite.Steps m.targetProgram bornT [1, 1] writtenT ∧
    Fork.Finite.Steps m.sourceProgram bornS [1, 1] writtenS ∧
    writtenT.state.heap p.location = some v ∧ writtenS.state.heap p.location = some w ∧
    At m plan reads writtenT writtenS ∧ Held m [inner, middle, outer] writtenT.state writtenS.state ∧
    Fork.Step m.targetProgram writtenT 0 [] nextT ∧ Fork.Step m.sourceProgram writtenS 0 [] nextS ∧
    At m plan reads nextT nextS ∧
    (∀ i, i ≠ 0 → nextT.threads[i]? = writtenT.threads[i]? ∧ nextS.threads[i]? = writtenS.threads[i]?)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
