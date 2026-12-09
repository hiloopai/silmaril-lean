module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Boot
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Pool

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

/-- The main body constructs the public, rooted referent and starts with an empty logical ownership map. -/
theorem prepared_initial :
    Initial noWrites Eq Eq view owners referent.location referent.tag bindings prepared prepared :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.prepared_initial

/-- The original installed tables meet the actual f and g lookup contracts. -/
theorem tables : CallTables (program true) (program false) noWrites Eq Eq :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.tables

/-- Substituting the unused main argument leaves the allocation driver unchanged. -/
theorem body_subst (target : Bool) (arg : Source.Result) : (body target).subst "main_arg" arg = body target :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.body_subst target arg

/-- The allocation and reference prefix is independent of the installed table. -/
theorem prepare (table : OpenCall.Program) (target : Bool) :
    Source.Steps (Entry.Allocation.Head table) 7 (body target) Sparse.empty (caller target) prepared :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.prepare table target

/-- The physical singleton pool dispatches main, allocates and initializes the
referent, and binds the incoming pointer through the reference rule. -/
theorem bootstrap_pool (target : Bool) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program target)) start (List.replicate 8 0)
      (PhaseScheduler.runtimePool (asThread (caller target), prepared)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.bootstrap_pool target

/-- The installed main body needs no free operands from its caller. -/
theorem main_closed (target : Bool) : freeNames (main target).body = [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.main_closed target

/-- Match the resolved main bodies from the physical empty state, including startup and cleanup. -/
theorem main_match :
    AtAll (program true) (program false) MainWorld Eq startExpr Sparse.empty startExpr Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.main_match

/-- Project actual physical singleton selections, preserving the exact
expression and state trace. Every selected index is zero. -/
theorem singleton_project {table : OpenCall.Program} {first last : Pool} {schedule : List Nat}
    {e : Source.Expr} (run : Concurrent.PoolSteps (Entry.Scheduled.Step table) first schedule last)
    (single : first.threads = [asThread e]) :
    ∃ out, Source.Steps (Entry.Scheduled.Head table) schedule.length e first.state out last.state ∧
      last.threads = [asThread out] ∧ schedule = List.replicate schedule.length 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.project run single

/-- Retain the exact no-fork thread trace so it can be replayed at any
matching slot in a larger physical pool. -/
theorem local_replay {table : OpenCall.Program} {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Scheduled.Head table) n e s out t) :
    Concurrent.LocalSteps (Entry.Scheduled.Step table) n (asThread e) s (asThread out) t :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.lift run

/-- Lift the exact primitive trace back to real slot-zero selections. -/
theorem singleton_replay {table : OpenCall.Program} {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Scheduled.Head table) n e s out t) :
    Concurrent.PoolSteps (Entry.Scheduled.Step table) (PhaseScheduler.runtimePool (asThread e, s))
      (List.replicate n 0) (PhaseScheduler.runtimePool (asThread out, t)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.replay run

/-- The open matcher gives progress after every actual singleton schedule. -/
theorem singleton_safe {target source : OpenCall.Program} {world : World} {observe : OpenCall.ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (sim : AtAll target source world observe a t b s) :
    Concurrent.PoolSafe (Entry.Scheduled.Step target) (PhaseScheduler.runtimePool (asThread a, t)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.singleton_safe sim

/-- Project and replay singleton traces, keeping the final world and observation. -/
theorem singleton_return {target source : OpenCall.Program} {world : World} {observe : OpenCall.ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (sim : AtAll target source world observe a t b s)
    {schedule : List Nat} {last : Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step target) (PhaseScheduler.runtimePool (asThread a, t)) schedule last)
    (result : last.threads[0]? = some (.inr value)) :
    ∃ schedule' last' value',
      Concurrent.PoolSteps (Entry.Scheduled.Step source) (PhaseScheduler.runtimePool (asThread b, s)) schedule' last' ∧
      last'.threads[0]? = some (.inr value') ∧ world last.state last'.state ∧ observe value value' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.singleton_return sim run result

/-- Every reachable running target slot has a physical next step. -/
theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program true)) start :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.target_safe

/-- Match every finite observation at main with the same result in a physical source run. -/
theorem match_return {schedule : List Nat} {last : Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last)
    (result : last.threads[0]? = some (.inr value)) :
    ∃ schedule' last',
      Concurrent.PoolSteps (Entry.Scheduled.Step (program false)) start schedule' last' ∧
      last'.threads[0]? = some (.inr value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.match_return run result

/-- The certified finite behavior is witnessed by a physical execution of target main. -/
theorem target_returns :
    ∃ schedule last,
      Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last ∧
      last.threads[0]? = some (.inr (.val [])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.target_returns

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
