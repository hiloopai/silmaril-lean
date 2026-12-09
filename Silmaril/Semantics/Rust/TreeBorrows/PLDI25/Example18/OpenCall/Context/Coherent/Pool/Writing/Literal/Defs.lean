module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal

open PhaseScheduler (Model Slot PhaseUsing entryT entryS)
open OpenCall (callExpr)

/-- A call carries the actual paired dispatch and the structural body
certificate, and a body cursor carries only its residual certificate. -/
abbrev Installed (m : Model) :=
  Callee.Installed m.targetProgram m.sourceProgram m.allowed m.scalarRel m.resultRel

/-- Only the Example 18 call sites need certificates. Other slots can
dispatch to installed bodies outside this class. -/
structure Calls (m : Model) : Prop where
  f : Installed m (callExpr "f" m.argFT) (callExpr "f" m.argFS)
  g : Installed m (callExpr "g" m.argGT) (callExpr "g" m.argGS)
  outside : ∀ q, m.allowed q → q.location.1 ≠ m.loc.1
  zero : m.scalarRel (.integer 0) (.integer 0)

/-- Before the first call, both current entry expressions have the
same number of concrete reductions left to their Reserved endpoints.
Afterward the existing phase calculus carries the local call evidence. -/
inductive Cursor (m : Model) : Slot → Slot → Prop where
  | entry {n : Nat} {t s : Slot} {t' s' : Sparse.State} :
      Entry.Interleaved.Prefix m.targetProgram m.loc.1 m.cell.location.1 (n + 1) t (entryT m t') →
      Entry.Interleaved.Prefix m.sourceProgram m.loc.1 m.cell.location.1 (n + 1) s (entryS m s') →
      PhaseUsing m (Installed m) (entryT m t') (entryS m s') →
      Cursor m t s
  | running {t s : Slot} : PhaseUsing m (Installed m) t s → Cursor m t s

/-- Use the same physical selection relation as the cleanup component.
Rank counts the remaining target syntax at a callee stutter. The literal
entry, activation and cleanup all take positive source steps. -/
@[expose] def CallerRel (m : Model) (p : Sparse.Place) (r : Nat) (t s : Config) : Prop :=
  r = Callee.rank (asThread t.1) ∧ Permits p t.2 s.2 ∧
    Cursor m (asThread t.1, t.2) (asThread s.1, s.2)

@[expose] def CallerWorld (m : Model) (p : Sparse.Place) (t s : Sparse.State) : Prop :=
  Permits p t s ∧ ∃ a b, Cursor m (a, t) (b, s)

/-- The literal caller expression and the chosen current loop expression
share the original physical heap. -/
@[expose] def initial (t : Sparse.State) (loc : Location) (old : Sparse.NumericTag)
    (argF argG : Source.Result) (peer : Source.Expr) (side : Bool) : Example18.Pool :=
  physical (Entry.Allocation.entryExpr (.pointer loc old) argF argG side) peer t

/-- The fixed two-slot observation on the original physical pools. -/
@[expose] def Adequacy (programT programS : OpenCall.Program) (t s : Example18.Pool) : Prop :=
  (Concurrent.FairDiverges (Entry.Scheduled.Step programT) t →
    Concurrent.FairDiverges (Entry.Scheduled.Step programS) s) ∧
  (∀ {schedule : List Nat} {last : Example18.Pool} {i : Nat} {value : Source.Result},
    Concurrent.PoolSteps (Entry.Scheduled.Step programT) t schedule last →
    last.threads[i]? = some (.inr value) →
    ∃ js last', Concurrent.PoolSteps (Entry.Scheduled.Step programS) s js last' ∧
      last'.threads[i]? = some (.inr value)) ∧
  Concurrent.PoolSafe (Entry.Scheduled.Step programT) t

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Literal
