module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

/-- The selected target slot can step at each running phase. Source
reducibility at a call supplies the lookup in its installed program. -/
theorem phase_progress {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es) :
    Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.phase_progress programs phase running sourceReady

/-- Every concrete target step restores the selected pair's phase. The
callee rank bounds stutter, and activation, publication, call exit and
return each make positive source progress. -/
theorem phase_step {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.phase_step programs phase running sourceReady step

/-- A callee that retains the caller preserves the Reserved activation site. -/
theorem preserve_site {m : Model} {t s t' s' : Sparse.State}
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (kept : OpenCall.PreservesCaller m.view m.owners m.loc t s t' s') :
    Activation.Site m.cell m.loc m.root m.via m.call t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.preserve_site site kept

/-- The checked activation traces establish Active ownership and retain disjoint public write permits. -/
theorem activation_runs {m : Model} {t s : Sparse.State}
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s) :
    ∃ t' s', Concurrent.LocalSteps (Activation.TraceStep m.targetProgram m.cell m.loc) 4
      (asThread m.restFT) t (.inl m.atGT) t' ∧
      Concurrent.LocalSteps (Activation.TraceStep m.sourceProgram m.cell m.loc) 4
        (asThread m.restFS) s (.inl m.atGS) s' ∧ Active m t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.activation_runs outside world site

/-- The call-free cleanup has physical progress from each running phase. -/
theorem cleanup_progress {m : Model} {t s : Slot} {e : Source.Expr}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (phase : CleanupPhase m t s)
    (running : t.1 = .inl e) : Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.cleanup_progress zero phase running

/-- Every physical cleanup selection has its checked source trace and next ownership phase. -/
theorem cleanup_match {m : Model} {t s : Slot} {e : Source.Expr} {next : Thread} {t' : Sparse.State}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (phase : CleanupPhase m t s)
    (running : t.1 = .inl e) (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      CleanupPhase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.cleanup_match zero phase running step

/-- At the literal post-g entry, the target free matches five source steps. -/
theorem cleanup_first_match {m : Model} {t s t' : Sparse.State} {next : Thread}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (active : Active m t s)
    (step : Activation.Step m.targetProgram t m.restGT next t') :
    ∃ s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) 5 (asThread m.restGS) s
      (.inl (afterFree m.call)) s' ∧ CleanupPhase m (next, t') (.inl (afterFree m.call), s') :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.cleanup_first_match zero active step

/-- A closed simulation with one slot at index zero. Carrying the physical
state in that slot makes phase evidence available to the scheduler's thread
relation. The singleton representation preserves the original reductions. -/
@[expose] def simulation (m : Model) (programs : RelatedPrograms m) :
    Concurrent.LocalSimulation (PackedStep m.targetProgram) (PackedStep m.sourceProgram) (Observe m) where
  stateRel _ _ threads := threads.length = 1
  threadRel i t s := i = 0 ∧ Phase m (unpack t) (unpack s)
  rank _ t _ := Callee.rank (unpack t).1
  progress := by
    intro _ _ _ _ _ _ lookup safe related
    exact Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_progress programs lookup safe related.2
  matchStep := by
    intro _ _ _ _ _ _ _ length lookup safe related step
    obtain ⟨n, peer, run, next, rank⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_match
        programs lookup safe related.2 step
    exact ⟨n, peer, (), run, by simpa only [List.length_set] using length, ⟨related.1, next⟩, rank⟩
  finish := by
    intro _ source _ _ _ _ _ _ related
    obtain ⟨value', rfl, observed⟩ :=
      Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_result related.2
    exact ⟨0, value', source.state, .refl, observed⟩

/-- The return phase has already matched the source's empty result. -/
theorem framed_finish {m : Model} (programs : RelatedPrograms m) :
    (simulation m programs).FramedFinish := by
  intro _ _ _ _ _ related _ targetAt sourceAt
  obtain ⟨_, impossible, _⟩ :=
    Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.packed_result
      (related.2.2 _ _ _ targetAt sourceAt).2
  cases impossible

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
