module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open PhaseScheduler (Slot runtimePool)

abbrev AtCaller := Caller.At

/-- At every endpoint of a singleton caller replay, selection in the
growing runtime can only make an ordinary step. -/
@[expose] def ReplayNoFork (program : OpenCall.Program) (s : Slot) : Prop :=
  ∀ {schedule last}, Concurrent.PoolSteps (Scheduled.Step program) (runtimePool s) schedule last →
    ∀ {e spawned next}, last.threads[0]? = some (.inl e) →
      Fork.Step program (runtimePool (.inl e, last.state)) 0 spawned next → spawned = []

/-- Source syntax for the literal caller and certified protected callees.
The ordinary calls retain their closed arguments. The child table is
checked separately on all arguments by reflection from its retag body. -/
@[expose] def CallerCode (m : PhaseScheduler.Model) (calls : Bool) : Source.Expr → Prop
  | .val _ | .place _ | .var _ | .initCall | .alloc _ => True
  | .copy e | .deref e _ | .free e | .endCall e => CallerCode m calls e
  | .write a b | .retag a b _ _ _ _ | .letE _ a b =>
      CallerCode m calls a ∧ CallerCode m calls b
  | .call fn arg => calls = true ∧
      ((fn = .val [.function "f"] ∧ arg = m.argFS.toExpr) ∨
       (fn = .val [.function "g"] ∧ arg = m.argGS.toExpr) ∨
       (fn = .val [.function "h"] ∧ CallerCode m calls arg))
  | _ => False

abbrev Position (m : PhaseScheduler.Model) (borrow : Readers.Loop.Scoped.Protected.Reborrow)
    (reads : Sparse.Place → Prop) :=
  EntryPosition m (Readers.Loop.Scoped.Protected.Phase m borrow reads)

abbrev PositionedFrames (m : PhaseScheduler.Model) (borrow : Readers.Loop.Scoped.Protected.Reborrow)
    (reads : Sparse.Place → Prop) :=
  CallerFrames m (Position m borrow reads) (fun p => p.location.1 ≠ borrow.location.1)

abbrev GrowingRelated (m : PhaseScheduler.Model) (site : Family.Spin.Site)
    (borrow : Readers.Loop.Scoped.Protected.Reborrow) (reads : Sparse.Place → Prop) :=
  RelatedUsing m (PositionedFrames (Family.Spin.Entry.installed m site) borrow reads) site

abbrev GrowingAdequacy (m : PhaseScheduler.Model) (site : Family.Spin.Site)
    (borrow : Readers.Loop.Scoped.Protected.Reborrow) (reads : Sparse.Place → Prop) :=
  AdequacyUsing m site (PositionedFrames (Family.Spin.Entry.installed m site) borrow reads)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
