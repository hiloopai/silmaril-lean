module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Concurrent.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain.Boot
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Compatibility

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
open PhaseScheduler (runtimePool)
open OpenCall (ResultRel)

private theorem running {e a : Source.Expr} (eq : asThread e = .inl a) :
    e = a ∧ e.toResult = none := by
  cases h : e.toResult <;> simp_all [asThread]

private theorem returned {e : Source.Expr} {v : Source.Result} (eq : asThread e = .inr v) :
    e.toResult = some v := by
  cases h : e.toResult <;> simp_all [asThread]

/-- Invert each actual selection in a physical singleton pool. -/
theorem project {table : OpenCall.Program} {first last : Pool} {schedule : List Nat}
    {e : Source.Expr} (run : Concurrent.PoolSteps (Entry.Scheduled.Step table) first schedule last)
    (single : first.threads = [asThread e]) :
    ∃ out, Source.Steps (Entry.Scheduled.Head table) schedule.length e first.state out last.state ∧
      last.threads = [asThread out] ∧ schedule = List.replicate schedule.length 0 := by
  induction run generalizing e with
  | refl => exact ⟨e, ⟨rfl, rfl⟩, single, rfl⟩
  | @cons first next last i schedule selected _ ih =>
    cases selected with
    | run atSlot step =>
      rw [single] at atSlot
      have index : i = 0 := by
        cases i <;> simp_all
      subst i
      have eq := Option.some.inj atSlot
      obtain ⟨rfl, _⟩ := running eq
      obtain ⟨out, step, rfl⟩ := step
      obtain ⟨final, tail, threads, indices⟩ := ih (e := out) (by simp [Concurrent.Pool.replace, single])
      refine ⟨final, ⟨out, _, step, tail⟩, threads, ?_⟩
      simpa only [List.length_cons, List.replicate_succ] using congrArg (0 :: ·) indices

theorem lift {table : OpenCall.Program} {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Scheduled.Head table) n e s out t) :
    Concurrent.LocalSteps (Entry.Scheduled.Step table) n (asThread e) s (asThread out) t := by
  induction n generalizing e s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    exact .refl
  | succ n ih =>
    obtain ⟨next, state, first, tail⟩ := run
    have localStep : Entry.Scheduled.Step table s e (asThread next) state := ⟨next, first, rfl⟩
    simpa only [asThread, Entry.Scheduled.running_primitive first] using
      (Concurrent.LocalSteps.cons localStep (ih tail))

theorem replay {table : OpenCall.Program} {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Scheduled.Head table) n e s out t) :
    Concurrent.PoolSteps (Entry.Scheduled.Step table) (runtimePool (asThread e, s))
      (List.replicate n 0) (runtimePool (asThread out, t)) := by
  simpa [runtimePool, Concurrent.Pool.replace] using
    (Concurrent.LocalSteps.toPool (pool := runtimePool (asThread e, s)) (i := 0) rfl (lift run))

theorem scheduled_trace {table : OpenCall.Program} {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Allocation.Head table) n e s out t) :
    Source.Steps (Entry.Scheduled.Head table) n e s out t := by
  induction n generalizing e s with
  | zero => exact run
  | succ n ih =>
    obtain ⟨next, state, first, tail⟩ := run
    obtain ⟨frames, redex, reduct, input, output, head⟩ := first
    exact ⟨next, state, ⟨frames, redex, reduct, input, output, .inl head⟩, ih tail⟩

theorem bootstrap_pool (target : Bool) :
    Concurrent.PoolSteps (Entry.Scheduled.Step (program target)) start (List.replicate 8 0)
      (runtimePool (asThread (caller target), prepared)) := by
  exact replay (scheduled_trace (bootstrap target))

private theorem progress_after {target source : OpenCall.Program} {world : World} {obs : ResultRel}
    {n rank : Nat} {a b out : Source.Expr} {t s next : Sparse.State}
    (sim : MatchAt target source world obs (n + 1) rank a t b s)
    (run : Source.Steps (Entry.Scheduled.Head target) n a t out next)
    (live : out.toResult = none) :
    Concurrent.Reducible (Entry.Scheduled.Step target) next out := by
  induction n generalizing rank a b t s with
  | zero =>
    obtain ⟨rfl, rfl⟩ := run
    rcases sim.2 with ⟨v, _, _, _, atResult, _⟩ | ⟨_, ⟨nextExpr, state, step⟩, _⟩
    · simp [live] at atResult
    · exact ⟨asThread nextExpr, state, nextExpr, step, rfl⟩
  | succ n ih =>
    obtain ⟨first, mid, step, tail⟩ := run
    obtain ⟨_, _, _, _, _, _, later⟩ := match_advance sim (Entry.Scheduled.running_primitive step) step
    exact ih later tail

theorem singleton_safe {target source : OpenCall.Program} {world : World} {observe : ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (sim : AtAll target source world observe a t b s) :
    Concurrent.PoolSafe (Entry.Scheduled.Step target) (runtimePool (asThread a, t)) := by
  intro schedule last run i e atSlot
  obtain ⟨out, trace, threads, _⟩ := project (e := a) run rfl
  rw [threads] at atSlot
  have index : i = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp at atSlot
  subst i
  have eq : asThread out = .inl e := by simpa using atSlot
  obtain ⟨rfl, live⟩ := running eq
  obtain ⟨_, atBudget⟩ := sim
  exact progress_after (atBudget (schedule.length + 1)) trace live

theorem singleton_return {target source : OpenCall.Program} {world : World} {observe : ResultRel}
    {a b : Source.Expr} {t s : Sparse.State} (sim : AtAll target source world observe a t b s)
    {schedule : List Nat} {last : Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step target) (runtimePool (asThread a, t)) schedule last)
    (result : last.threads[0]? = some (.inr value)) :
    ∃ schedule' last' value',
      Concurrent.PoolSteps (Entry.Scheduled.Step source) (runtimePool (asThread b, s)) schedule' last' ∧
      last'.threads[0]? = some (.inr value') ∧ world last.state last'.state ∧ observe value value' := by
  obtain ⟨out, trace, threads, _⟩ := project (e := a) run rfl
  rw [threads] at result
  have eq : asThread out = .inr value := by simpa using result
  obtain ⟨w, count, state, sourceRun, owned, seen⟩ := finite_returns sim trace (returned eq)
  refine ⟨List.replicate count 0, runtimePool (asThread w.toExpr, state), w, replay sourceRun, ?_, owned, seen⟩
  cases w <;> rfl

theorem target_safe : Concurrent.PoolSafe (Entry.Scheduled.Step (program true)) start :=
  singleton_safe main_match

theorem match_return {schedule : List Nat} {last : Pool} {value : Source.Result}
    (run : Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last)
    (result : last.threads[0]? = some (.inr value)) :
    ∃ schedule' last',
      Concurrent.PoolSteps (Entry.Scheduled.Step (program false)) start schedule' last' ∧
      last'.threads[0]? = some (.inr value) := by
  obtain ⟨schedule', last', _, trace, observed, _, rfl⟩ := singleton_return main_match run result
  exact ⟨schedule', last', trace, observed⟩

/-- Extending an installed table without changing any existing lookup
preserves every already justified scheduled reduction. -/
private theorem extend_step {old new : OpenCall.Program}
    (extendsTable : ∀ {name fn}, old name = some fn → new name = some fn)
    {e out : Source.Expr} {s t : Sparse.State}
    (step : Source.PrimStep (Entry.Scheduled.Head old) e s out t []) :
    Source.PrimStep (Entry.Scheduled.Head new) e s out t [] := by
  obtain ⟨frames, redex, reduct, rfl, rfl, head⟩ := step
  refine ⟨frames, redex, reduct, rfl, rfl, ?_⟩
  rcases head with allocated | other
  · apply Or.inl
    cases allocated with
    | alloc fresh vacant => exact .alloc fresh vacant
    | entry head =>
      apply Entry.Allocation.Head.entry
      cases head with
      | initCallIS => exact .initCallIS _
      | retagIS effect => exact .retagIS effect
      | copyBind head => exact .copyBind head
      | openCall head =>
        apply Entry.Head.openCall
        cases head with
        | write size byte tree access => exact .write size byte tree access
        | pure head =>
          apply OpenCall.Head.pure
          cases head with
          | callPS lookup => exact .callPS (extendsTable lookup)
          | letPS value => exact .letPS value
          | refPS place => exact .refPS place
          | casePS nonnegative arm => exact .casePS nonnegative arm
  · exact .inr other

private theorem extend_trace {old new : OpenCall.Program}
    (extendsTable : ∀ {name fn}, old name = some fn → new name = some fn)
    {n : Nat} {e out : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Scheduled.Head old) n e s out t) :
    Source.Steps (Entry.Scheduled.Head new) n e s out t := by
  induction n generalizing e s with
  | zero => exact run
  | succ n ih =>
    obtain ⟨out, state, first, tail⟩ := run
    exact ⟨out, state, extend_step extendsTable first, ih tail⟩

private theorem install_main {side : Bool} {name : String} {fn : OpenCall.Function}
    (lookup : helpers side name = some fn) : program side name = some fn := by
  by_cases atMain : name = "main"
  · simp [helpers, atMain] at lookup
  · simpa only [program, ite_eq_right atMain] using lookup

theorem target_returns :
    ∃ schedule last,
      Concurrent.PoolSteps (Entry.Scheduled.Step (program true)) start schedule last ∧
      last.threads[0]? = some (.inr (.val [])) := by
  obtain ⟨n, state, tail⟩ := closed_terminates helper_tables (fun _ h => h.elim)
    rfl prepared_initial (argFT := fArg) (argGT := gArg) rfl rfl
  have run := trace_append (scheduled_trace (bootstrap true)) (extend_trace install_main tail)
  exact ⟨List.replicate (8 + n) 0, runtimePool (.inr (.val []), state), replay run, rfl⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.EmptyMain
