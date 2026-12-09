module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Complete.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Prefix

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole

private theorem finite_at {target source : Program} {world : World} {observe : ResultRel}
    {n rank : Nat} {a b lastT : Source.Expr} {t s finalT : Sparse.State} {v : Source.Result}
    (sim : MatchAt target source world observe (n + 1) rank a t b s)
    (actual : Source.Steps (Entry.Scheduled.Head target) n a t lastT finalT) (returned : lastT.toResult = some v) :
    ∃ w count finalS, Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr finalS ∧
      world finalT finalS ∧ observe v w := by
  induction n generalizing a b t s rank with
  | zero =>
    obtain ⟨rfl, rfl⟩ := actual
    exact match_return sim returned
  | succ n ih =>
    obtain ⟨out, next, first, rest⟩ := actual
    obtain ⟨count, _, outS, nextS, trace, _, later⟩ :=
      match_advance sim (Entry.Scheduled.running_primitive first) first
    obtain ⟨w, more, finalS, tail, held, results⟩ := ih later rest
    exact ⟨w, count + more, finalS, trace_append trace tail, held, results⟩

theorem finite_returns {target source : Program} {world : World} {observe : ResultRel}
    {n : Nat} {a b lastT : Source.Expr} {t s finalT : Sparse.State} {v : Source.Result}
    (sim : AtAll target source world observe a t b s)
    (actual : Source.Steps (Entry.Scheduled.Head target) n a t lastT finalT) (returned : lastT.toResult = some v) :
    ∃ w count finalS, Source.Steps (Entry.Scheduled.Head source) count b s w.toExpr finalS ∧
      world finalT finalS ∧ observe v w := by
  obtain ⟨_, atBudget⟩ := sim
  exact finite_at (atBudget (n + 1)) actual returned

private theorem suffix_finishes {final : World} {counts : List Nat}
    {target source : Thread} {t s : Sparse.State}
    (suffix : SuffixRefines final counts target t source s) :
    ∃ next, Concurrent.LocalSteps SuffixStep counts.length target t (.inr (.val [])) next := by
  induction counts generalizing target source t s with
  | nil =>
    have same := suffix.1
    subst target
    exact ⟨t, .refl⟩
  | cons count rest ih =>
    cases target with
    | inr v => exact False.elim suffix
    | inl e =>
      obtain ⟨⟨next, state, step⟩, matchesStep⟩ := suffix
      obtain ⟨peer, after, _, residual⟩ := matchesStep step
      obtain ⟨done, tail⟩ := ih residual
      exact ⟨done, .cons step tail⟩

private theorem scheduled_continuation {program : Program} {e : Source.Expr} {a b : Sparse.State} {next : Thread}
    (step : Activation.Step program a e next b) : Entry.Scheduled.Step program a e next b :=
  (Entry.Scheduled.activation_step_iff ⟨next, b, step⟩).mpr step

private theorem scheduled_allocation {program : Program} {n : Nat} {e b : Source.Expr} {s t : Sparse.State}
    (run : Source.Steps (Entry.Allocation.Head program) n e s b t) :
    Source.Steps (Entry.Scheduled.Head program) n e s b t := by
  induction n generalizing e s with
  | zero => exact run
  | succ n ih =>
    obtain ⟨out, next, step, tail⟩ := run
    exact ⟨out, next, allocation_step step, ih tail⟩

/-- The checked post-g suffix reaches the target unit result in four selections. -/
theorem cleanup_terminates {m : PhaseScheduler.Model} {t s : Sparse.State}
    (active : PhaseScheduler.Active m t s) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    ∃ done, Source.Steps (Entry.Scheduled.Head m.targetProgram) 4 m.restGT t (.val []) done := by
  have kept := Callee.keep_pure m.activeView m.owners m.loc t s
  obtain ⟨⟨next, state, step⟩, matchesStep⟩ :=
    post_g_suffix_of_resume active.world.framed kept active.owned active.cleanup active.zero active.size zero
  obtain ⟨_, _, _, suffix⟩ := matchesStep step
  obtain ⟨done, tail⟩ := suffix_finishes suffix
  have localRun := Concurrent.LocalSteps.cons step tail
  exact ⟨done, expression_trace
    (fun edge => scheduled_continuation (Activation.after_g_to_step (.inl edge))) localRun rfl rfl⟩

theorem closed_terminates {target source : Program} {allowed : Sparse.Place → Prop}
    {scalar : ScalarRel} {args : ResultRel} {view : HeapletView} {owners : CallMap}
    {loc : Location} {old : Sparse.NumericTag} {env : Environment} {t s : Sparse.State}
    (tables : Tables target source allowed scalar args)
    (outside : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : scalar (.integer 0) (.integer 0))
    (init : Initial allowed scalar args view owners loc old env t s)
    {argFT argFS argGT argGS : Source.Result}
    (argsF : args argFT argFS) (argsG : args argGT argGS) :
    ∃ count finalT, Source.Steps (Entry.Scheduled.Head target) count
      (Entry.Allocation.entryExpr (.pointer loc old) argFT argGT true) t (.val []) finalT := by
  obtain ⟨block, atFT, atFS, afterGT, afterGS, entryT, _, _, calls, _, _, cleanup⟩ :=
    Entry.run_example18 (programT := target) (programS := source) init.related init.wfT init.wfS
      init.rootT init.rootS init.byte init.bounds tables.related argsF argsG tables.f tables.g init.writes outside zero
  obtain ⟨count, _, caller⟩ := calls.target
  let p := Entry.Allocation.cell s block
  let call := s.nextCall
  let first := Entry.beforeF p call argFT argGT true
  let after := OpenCall.afterG p call true
  have body : Source.Steps (Entry.Scheduled.Head target) count first atFT after afterGT :=
    expression_trace (fun edge => scheduled_continuation edge) caller rfl rfl
  obtain ⟨done, tail⟩ := suffix_finishes cleanup
  have exit : Source.Steps (Entry.Scheduled.Head target) 4 after afterGT (.val []) done :=
    expression_trace (fun edge => scheduled_continuation (Activation.after_g_to_step (.inl edge))) tail rfl rfl
  exact ⟨_, done, trace_append (trace_append (scheduled_allocation entryT) body) exit⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole
