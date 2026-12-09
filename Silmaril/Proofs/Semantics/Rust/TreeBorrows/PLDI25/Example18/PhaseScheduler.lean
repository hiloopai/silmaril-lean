module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Pool
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Effect.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Trace.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.AfterG.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Prefix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
open OpenCall (Program PreservesCaller seq overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
open Peer.Reciprocal (keeps_callee keeps_free keeps_store keeps_trans keeps_activation keeps_exit keeps_exit_run)

private theorem preserve_cell {s s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    (domain : ∀ l, (s'.heap l).isSome = (s.heap l).isSome)
    (blocks : s'.blocks = s.blocks) (cell : LocalCell s loc tag) : LocalCell s' loc tag := by
  refine ⟨?_, ?_⟩
  · intro off
    rw [domain]
    exact cell.cell off
  · rw [blocks]
    exact cell.root

theorem preserve_site {m : Model} {t s t' s' : Sparse.State}
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (kept : PreservesCaller m.view m.owners m.loc t s t' s') :
    Activation.Site m.cell m.loc m.root m.via m.call t' s' :=
  ⟨site.size, ⟨site.cleanup.separate,
    preserve_cell kept.targetDomain kept.targetBlocks site.cleanup.targetCell,
    preserve_cell kept.sourceDomain kept.sourceBlocks site.cleanup.sourceCell⟩,
    (kept.sourceDomain m.loc).trans site.allocated,
    by simpa only [Activation.RetagAllocation, kept.targetBlocks] using site.targetTree,
    by simpa only [Activation.RetagAllocation, kept.sourceBlocks] using site.sourceTree⟩

private theorem writes_activate {m : Model} {t s : Sparse.State} {p : Sparse.Place}
    (before : Callee.PublicStore m.view m.owners m.loc t s p) (disjoint : p.location.1 ≠ m.loc.1) :
    Callee.PublicStore m.activeView m.owners m.loc
      (Activation.activatedState t m.loc m.via 0) (Activation.activatedState s m.loc m.via 10) p := by
  refine ⟨before.size, before.outside, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (localCell | ⟨c, tag, payload, active, found, mem⟩)
    · exact before.writable (Or.inl localCell)
    · rcases active with ⟨_, here⟩ | old
      · exact before.outside here
      · exact before.writable (Or.inr ⟨c, tag, payload, old, found, mem⟩)
  · simpa [Activation.activatedState, overwrite, before.outside] using before.allocatedT
  · simpa [Activation.activatedState, overwrite, before.outside] using before.allocatedS
  · simpa [Activation.activatedState, overwrite, disjoint] using before.treeT
  · simpa [Activation.activatedState, overwrite, disjoint] using before.treeS

theorem activation_runs {m : Model} {t s : Sparse.State}
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s) :
    ∃ t' s', Concurrent.LocalSteps (Activation.TraceStep m.targetProgram m.cell m.loc) 4
      (asThread m.restFT) t (.inl m.atGT) t' ∧
      Concurrent.LocalSteps (Activation.TraceStep m.sourceProgram m.cell m.loc) 4
        (asThread m.restFS) s (.inl m.atGS) s' ∧ Active m t' s' := by
  obtain ⟨target, source, activated, owned, cleanup, zero⟩ := Activation.activate_after_f_trace
    (programT := m.targetProgram) (programS := m.sourceProgram) m.argGT m.argGS world.framed site
  exact ⟨_, _, target, source,
    ⟨⟨activated, fun p h => writes_activate (world.writes p h) (outside p h)⟩, owned, cleanup, zero, site.size⟩⟩

private theorem activation_ready {m : Model} {t s : Sparse.State}
    {pending : Source.Expr → Source.Expr → Prop}
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag
      m.cell.location m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s) :
    PhaseUsing m pending (asThread m.restFT, t) (asThread m.restFS, s) := by
  obtain ⟨_, _, target, source, active⟩ := activation_runs outside world site
  exact .activating (n := 3) .copy target source active

private theorem lift_run {step bigger : OpenCall.LeafStep} {n : Nat}
    {first last : Thread} {s s' : Sparse.State}
    (includeStep : ∀ {e a b next}, step a e next b → bigger a e next b)
    (run : Concurrent.LocalSteps step n first s last s') :
    Concurrent.LocalSteps bigger n first s last s' := by
  induction run with
  | refl => exact .refl
  | cons edge _ ih => exact .cons (includeStep edge) ih

private theorem append_run {step : OpenCall.LeafStep} {n k : Nat}
    {first mid last : Thread} {s s' s'' : Sparse.State}
    (prefixRun : Concurrent.LocalSteps step n first s mid s')
    (suffixRun : Concurrent.LocalSteps step k mid s' last s'') :
    Concurrent.LocalSteps step (k + n) first s last s'' := by
  induction prefixRun with
  | refl => exact suffixRun
  | cons step _ ih => exact .cons step (ih suffixRun)

private theorem skip_source_free_let {program : Program} {s final : Sparse.State}
    {loc localLoc : Location} {via localTag : Sparse.NumericTag} {call : CallId}
    (run : Concurrent.LocalSteps (Activation.Step program) 4
      (.inl (writeThenFree loc via localLoc localTag call)) s (.inl (exit call)) final) :
    Concurrent.LocalSteps (Activation.Step program) 3
      (.inl (writeThenFree loc via localLoc localTag call)) s (.inl (afterFree call)) final ∧
    (∀ p : Sparse.Place, p.location.1 ≠ loc.1 → p.location.1 ≠ localLoc.1 → Keeps p s final) := by
  cases run with
  | cons write tail =>
    obtain ⟨rfl, _, _, _, _, rfl⟩ := Steps.write_step_inv write
    cases tail with
    | cons bind tail =>
      obtain ⟨rfl, rfl⟩ := Steps.let_step_inv bind
      cases tail with
      | cons free tail =>
        obtain ⟨rfl, rfl⟩ := Steps.free_step_inv free
        cases tail with
        | cons last tail =>
          cases tail
          have same := (Steps.let_step_inv last).2
          cases same
          exact ⟨.cons write (.cons bind (.cons free .refl)),
            fun _ protectedBlock localBlock => keeps_trans (keeps_store protectedBlock) (keeps_free localBlock)⟩

private theorem target_free_expr {cell : Sparse.Place} {call : CallId} (size : cell.size = 1) :
    asThread (OpenCall.afterG cell call true) = .inl (freeThenExit cell.location cell.tag call) := by
  obtain ⟨loc, tag, n⟩ := cell
  change n = 1 at size
  subst n
  rfl

private theorem cleanup_ready {m : Model} {t s : Sparse.State} (zero : m.scalarRel (.integer 0) (.integer 0))
    (active : Active m t s) :
    asThread m.restGT = .inl (freeThenExit m.cell.location m.cell.tag m.call) ∧
    Concurrent.Reducible (Activation.Step m.targetProgram) t (freeThenExit m.cell.location m.cell.tag m.call) ∧
    ∃ source',
      Concurrent.LocalSteps (Activation.Step m.sourceProgram) 5 (asThread m.restGS) s
        (.inl (afterFree m.call)) source' ∧
      CleanupPhase m (.inl (afterFree m.call), freeCell t m.cell.location) (.inl (afterFree m.call), source') ∧
      (∀ p, PhaseScheduler.Peer.Separate m p → Keeps p s source') := by
  obtain ⟨_, load, numeric⟩ := after_g_to_suffix active.world.framed active.cleanup active.size
  have start := target_free_expr (call := m.call) active.size
  obtain ⟨source', target', st, tt, rel, pub, wf, retag⟩ := store_free_publish
    active.world.framed.related active.world.framed.wf
    (OpenCall.frame_activated active.world.framed.frame) active.owned numeric active.cleanup
    active.zero zero
  have targetRun := lift_run (fun edge => Activation.after_g_to_step (Or.inl edge))
    (prefix_steps_to_suffix tt) (bigger := Activation.Step m.targetProgram)
  have sourceRun := lift_run (fun edge => Activation.after_g_to_step (Or.inl edge))
    (prefix_steps_to_suffix st) (bigger := Activation.Step m.sourceProgram)
  obtain ⟨beforeLet, kept⟩ := skip_source_free_let sourceRun
  have loadRun := lift_run (fun edge => Activation.after_g_to_step edge) load
    (bigger := Activation.Step m.sourceProgram)
  cases targetRun with
  | cons free tail =>
    obtain ⟨rfl, rfl⟩ := Steps.free_step_inv free
    cases tail with
    | cons bind tail =>
      cases tail
      have same := (Steps.let_step_inv bind).2
      cases same
      exact ⟨start, ⟨_, _, free⟩, source', append_run loadRun beforeLet, .published rel pub wf retag,
        fun _ policy => kept _ policy.protectedBlock policy.pointerBlock⟩

theorem cleanup_first_match {m : Model} {t s t' : Sparse.State} {next : Thread}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (active : Active m t s)
    (step : Activation.Step m.targetProgram t m.restGT next t') :
    ∃ s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) 5 (asThread m.restGS) s
      (.inl (afterFree m.call)) s' ∧ CleanupPhase m (next, t') (.inl (afterFree m.call), s') := by
  obtain ⟨_, _, s', run, phase, _⟩ := cleanup_ready zero active
  have same : m.restGT = freeThenExit m.cell.location m.cell.tag m.call :=
    Sum.inl.inj (target_free_expr (call := m.call) active.size)
  rw [same] at step
  obtain ⟨rfl, rfl⟩ := Steps.free_step_inv step
  exact ⟨s', run, phase⟩

theorem cleanup_target_returns {m : Model} {t s : Sparse.State}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (active : Active m t s) :
    ∃ final, Concurrent.LocalSteps (Activation.Step m.targetProgram) 4 (asThread m.restGT) t
      (.inr (.val [])) final := by
  obtain ⟨_, _, numeric⟩ := after_g_to_suffix active.world.framed active.cleanup active.size
  obtain ⟨_, _, _, target, rel, pub, wf, retag⟩ := store_free_publish
    active.world.framed.related active.world.framed.wf
    (OpenCall.frame_activated active.world.framed.frame) active.owned numeric active.cleanup active.zero zero
  obtain ⟨ended, edge⟩ := (match_published_exit rel pub wf retag).1
  rw [Model.restGT, target_free_expr (call := m.call) active.size]
  have targetRun := lift_run (fun edge => Activation.after_g_to_step (Or.inl edge))
    (prefix_steps_to_suffix target) (bigger := Activation.Step m.targetProgram)
  exact ⟨ended, append_run targetRun
    (.cons (Activation.after_g_to_step (Or.inl (step_to_suffix edge))) (.cons (Steps.let_step ended _) .refl))⟩

theorem cleanup_progress {m : Model} {t s : Slot} {e : Source.Expr}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (phase : CleanupPhase m t s)
    (running : t.1 = .inl e) : Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e := by
  cases phase with
  | cleanup state =>
    obtain ⟨start, progress, _⟩ := cleanup_ready zero state
    rw [start] at running
    cases running
    exact progress
  | published =>
    cases running
    exact ⟨_, _, Steps.let_step _ _⟩
  | exit rel pub wf retag =>
    cases running
    obtain ⟨⟨_, progress⟩, _⟩ := match_published_exit rel pub wf retag
    exact ⟨_, _, Activation.after_g_to_step (Or.inl (step_to_suffix progress))⟩
  | ended =>
    cases running
    exact ⟨_, _, Steps.let_step _ _⟩
  | returned => cases running

theorem phase_progress_using {m : Model} {pending : Source.Expr → Source.Expr → Prop}
    {t s : Slot} {e : Source.Expr} (zero : m.scalarRel (.integer 0) (.integer 0))
    (phase : PhaseUsing m pending t s) (running : t.1 = .inl e)
    (ready : ∀ {perm view a b k l}, t.1 = .inl (seq a k) → s.1 = .inl (seq b l) → pending a b →
      Callee.World m.allowed m.scalarRel view
        m.owners m.call m.tag m.cell.location m.loc perm t.2 s.2 →
      Concurrent.Reducible (Activation.Step m.targetProgram) t.2 (seq a k)) :
    Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e := by
  cases phase with
  | reserved pending world _ =>
    cases running
    exact ready (perm := .reserved false) rfl rfl pending world
  | activating _ run _ _ =>
    rw [running] at run
    cases run with
    | cons step _ => exact ⟨_, _, Activation.trace_step step⟩
  | active pending state =>
    cases running
    exact ready (perm := .active) rfl rfl pending state.world
  | cleanup h => exact cleanup_progress zero (.cleanup h) running
  | published r p w a => exact cleanup_progress zero (.published r p w a) running
  | exit r p w a => exact cleanup_progress zero (.exit r p w a) running
  | ended h => exact cleanup_progress zero (.ended h) running
  | returned => cases running

theorem phase_progress {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es) :
    Concurrent.Reducible (Activation.Step m.targetProgram) t.2 e := by
  apply phase_progress_using programs.zero phase running
  intro _ _ _ _ _ _ _ sourceAt pending world
  exact Callee.framed_callee_progress programs.tables pending world (sourceReady sourceAt)

theorem cleanup_step_separate {m : Model} (zero : m.scalarRel (.integer 0) (.integer 0)) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : CleanupPhase m t s) (running : t.1 = .inl e)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      CleanupPhase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      (∀ p : Sparse.Place, PhaseScheduler.Peer.Separate m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s') := by
  cases phase with
  | cleanup state =>
    obtain ⟨start, _, s', run, published, kept⟩ := cleanup_ready zero state
    rw [start] at running
    cases running
    obtain ⟨rfl, rfl⟩ := Steps.free_step_inv step
    exact ⟨5, _, s', run, published, nofun, fun p policy _ _ => ⟨keeps_free policy.pointerBlock, kept p policy⟩⟩
  | published rel pub wf retag =>
    cases running
    obtain ⟨rfl, rfl⟩ := Steps.let_step_inv step
    exact ⟨1, _, _, .cons (Steps.let_step _ _) .refl, .exit rel pub wf retag, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | exit rel pub wf retag =>
    cases running
    obtain ⟨_, matchExit⟩ := match_published_exit rel pub wf retag
    have edge := Steps.exit_step_reduce step
    obtain ⟨_, _, _, _, _, _, stateEq⟩ := step_exit_iff.mp edge
    have ended : m.call ∉ t'.calls := by simp [stateEq]
    obtain ⟨rfl, s', run, erased, publicByte⟩ := matchExit edge
    exact ⟨1, _, s', lift_run (fun h => Activation.after_g_to_step (Or.inl (step_to_suffix h))) run,
      .ended ⟨erased, publicByte, ended, by rwa [erased.calls]⟩, nofun, fun _ _ clearT clearS => ⟨keeps_exit clearT edge, keeps_exit_run clearS run⟩⟩
  | ended post =>
    cases running
    obtain ⟨rfl, rfl⟩ := Steps.let_step_inv step
    exact ⟨1, _, _, .cons (Steps.let_step _ _) .refl, .returned post, nofun, fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | returned => cases running

theorem cleanup_match {m : Model} {t s : Slot} {e : Source.Expr} {next : Thread} {t' : Sparse.State}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (phase : CleanupPhase m t s)
    (running : t.1 = .inl e) (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      CleanupPhase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) := by
  obtain ⟨n, peer, s', run, phase', bound, _⟩ :=
    cleanup_step_separate zero phase running step
  exact ⟨n, peer, s', run, phase', bound⟩

theorem cleanup_step_effect {m : Model} (zero : m.scalarRel (.integer 0) (.integer 0)) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : CleanupPhase m t s) (running : t.1 = .inl e)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      CleanupPhase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      (∀ p : Sparse.Place, Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s') := by
  obtain ⟨n, peer, s', run, nextPhase, rank, frame⟩ := cleanup_step_separate zero phase running step
  exact ⟨n, peer, s', run, nextPhase, rank, fun p policy => frame p policy.toSeparate⟩

private theorem cleanup_to_phase {m : Model} {pending : Source.Expr → Source.Expr → Prop} {t s : Slot} (phase : CleanupPhase m t s) : PhaseUsing m pending t s := by
  cases phase with
  | cleanup h => exact .cleanup h
  | published r p w a => exact .published r p w a
  | exit r p w a => exact .exit r p w a
  | ended h => exact .ended h
  | returned h => exact .returned h

private theorem reuse_cleanup {m : Model} {pending : Source.Expr → Source.Expr → Prop} {t s : Slot} {e : Source.Expr} {next : Thread}
    {t' : Sparse.State} (zero : m.scalarRel (.integer 0) (.integer 0)) (phase : CleanupPhase m t s)
    (running : t.1 = .inl e) (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      PhaseUsing m pending (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      (∀ p : Sparse.Place, Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s') := by
  obtain ⟨n, peer, s', run, phase', rank, kept⟩ := cleanup_step_effect zero phase running step
  exact ⟨n, peer, s', run, cleanup_to_phase phase', rank, kept⟩

theorem phase_step_effect_using {m : Model} {pending : Source.Expr → Source.Expr → Prop}
    {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : PhaseUsing m pending t s) (running : t.1 = .inl e)
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (zero : m.scalarRel (.integer 0) (.integer 0))
    (callG : pending (OpenCall.callExpr "g" m.argGT) (OpenCall.callExpr "g" m.argGS))
    (matchCallee : ∀ {perm view a b k l}, t.1 = .inl (seq a k) → s.1 = .inl (seq b l) → pending a b →
      Callee.World m.allowed m.scalarRel view m.owners m.call m.tag m.cell.location m.loc perm t.2 s.2 →
      Activation.Step m.targetProgram t.2 (seq a k) next t' →
      ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n (.inl (seq b l)) s.2 peer s' ∧
        Callee.World m.allowed m.scalarRel view m.owners m.call m.tag m.cell.location m.loc perm t' s' ∧
        PreservesCaller view m.owners m.loc t.2 s.2 t' s' ∧
        Callee.CallNextUsing pending m.resultRel k l next peer ∧
        (n = 0 → Callee.rank next < Callee.rank (.inl (seq a k))) ∧
        Callee.Effect m.allowed t.2 s.2 t' s')
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      PhaseUsing m pending (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      (∀ p : Sparse.Place, Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s') := by
  cases phase with
  | reserved pending world site =>
    cases running
    obtain ⟨n, peer, s', run, world', kept, residual, smaller, effect⟩ :=
      matchCallee (perm := .reserved false) rfl rfl pending world step
    have site' := preserve_site site kept
    refine ⟨n, peer, s', run, ?_, smaller, fun _ policy _ _ => keeps_callee policy effect⟩
    cases residual with
    | pending p => exact .reserved p world' site'
    | resumed _ => exact activation_ready outside world' site'
  | @activating n target source endT endS shape runT runS activated =>
    rw [running] at shape runT
    cases runT with
    | cons planned tail =>
      obtain ⟨nextShape, nextEq, nextState⟩ := Steps.activation_step shape (rest := m.atGT) rfl step (Activation.trace_step planned)
      subst next
      subst t'
      obtain ⟨sourceThread, sourceState⟩ := s
      cases runS with
      | cons sourceStep tailS =>
        refine ⟨1, _, _, .cons (Activation.trace_step sourceStep) .refl, ?_, nofun,
          fun _ policy _ _ => ⟨keeps_activation policy.toSeparate planned,
            keeps_activation policy.toSeparate sourceStep⟩⟩
        cases n with
        | zero =>
          cases tail
          cases tailS
          exact .active callG activated
        | succ n => exact .activating nextShape tail tailS activated
  | active pending state =>
    cases running
    obtain ⟨n, peer, s', run, world', kept, residual, smaller, effect⟩ :=
      matchCallee (perm := .active) rfl rfl pending state.world step
    obtain ⟨owned, cleanup, zero⟩ := OpenCall.preserve_store_premises kept state.owned state.cleanup state.zero
    have state' : Active m t' s' := ⟨world', owned, cleanup, zero, state.size⟩
    refine ⟨n, peer, s', run, ?_, smaller, fun _ policy _ _ => keeps_callee policy effect⟩
    cases residual with
    | pending p => exact .active p state'
    | resumed _ => exact .cleanup state'
  | cleanup h => exact reuse_cleanup zero (.cleanup h) running step
  | published r p w a => exact reuse_cleanup zero (.published r p w a) running step
  | exit r p w a => exact reuse_cleanup zero (.exit r p w a) running step
  | ended h => exact reuse_cleanup zero (.ended h) running step
  | returned => cases running

theorem phase_step_effect {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      (∀ p : Sparse.Place, Policy m p → Unprotected p t.2 → Unprotected p s.2 →
        Keeps p t.2 t' ∧ Keeps p s.2 s') := by
  refine phase_step_effect_using phase running programs.otherBlock programs.zero (.call programs.argsG) ?_ step
  intro _ _ _ _ _ _ _ sourceAt pending world actual
  exact Callee.framed_callee_step_effect programs.tables pending world (sourceReady sourceAt) actual

theorem phase_step {m : Model} (programs : RelatedPrograms m) {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (phase : Phase m t s) (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) := by
  obtain ⟨n, peer, s', run, related, rank, _⟩ := phase_step_effect programs phase running sourceReady step
  exact ⟨n, peer, s', run, related, rank⟩

theorem return_inv {m : Model} {pending : Source.Expr → Source.Expr → Prop} {t s : Slot} {value : Source.Result}
    (phase : PhaseUsing m pending t s) (returned : t.1 = .inr value) :
    value = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | activating shape _ _ _ =>
    rw [returned] at shape
    cases shape
  | returned post =>
    cases returned
    exact ⟨rfl, rfl, post⟩
  | _ => cases returned

theorem source_ready {program : Program} {source : PackedPool} {i : Nat} {peer : PackedThread}
    (safe : Concurrent.PoolSafe (PackedStep program) source)
    (lookup : source.threads[i]? = some peer) {e : Source.Expr} (running : (unpack peer).1 = .inl e) :
    Concurrent.Reducible (Activation.Step program) (unpack peer).2 e := by
  have h : peer = .inl (e, (unpack peer).2) := by
    conv => lhs; rw [← Pool.pack_unpack peer]
    change pack ((unpack peer).1, (unpack peer).2) = _
    rw [running]
    rfl
  rw [h] at lookup
  obtain ⟨_, _, next, state, step, _⟩ := safe .refl lookup
  exact ⟨next, state, step⟩

theorem packed_progress {m : Model} (programs : RelatedPrograms m) {source : PackedPool}
    {i : Nat} {e : PackedExpr} {peer : PackedThread} {unitState : Unit}
    (lookup : source.threads[i]? = some peer) (safe : Concurrent.PoolSafe (PackedStep m.sourceProgram) source)
    (phase : Phase m (.inl e.1, e.2) (unpack peer)) :
    Concurrent.Reducible (PackedStep m.targetProgram) unitState e := by
  obtain ⟨next, state, step⟩ := phase_progress programs phase rfl (source_ready safe lookup)
  exact ⟨pack (next, state), (), next, state, step, rfl⟩

theorem packed_match {m : Model} (programs : RelatedPrograms m) {source : PackedPool}
    {i : Nat} {e : PackedExpr} {peer next : PackedThread} {unitState unitNext : Unit}
    (lookup : source.threads[i]? = some peer) (safe : Concurrent.PoolSafe (PackedStep m.sourceProgram) source)
    (phase : Phase m (.inl e.1, e.2) (unpack peer))
    (step : PackedStep m.targetProgram unitState e next unitNext) :
    ∃ n peer', Concurrent.LocalSteps (PackedStep m.sourceProgram) n peer source.state peer' () ∧
      Phase m (unpack next) (unpack peer') ∧
      (n = 0 → Callee.rank (unpack next).1 < Callee.rank (.inl e.1)) := by
  obtain ⟨thread, t', edge, rfl⟩ := step
  obtain ⟨n, matched, s', run, continued, stutter⟩ :=
    phase_step programs phase rfl (source_ready safe lookup) edge
  have one : source.state = () := Subsingleton.elim _ _
  have packed := Pool.pack_local run
  change Concurrent.LocalSteps (PackedStep m.sourceProgram) n (pack (unpack peer)) ()
    (pack (matched, s')) () at packed
  rw [Pool.pack_unpack] at packed
  exact ⟨n, pack (matched, s'), by simpa only [one] using packed,
    by simpa only [Pool.unpack_pack] using continued,
    by simpa only [Pool.unpack_pack] using stutter⟩

theorem packed_result {m : Model} {peer : PackedThread} {result : PackedResult}
    (phase : Phase m (unpack (.inr result)) (unpack peer)) :
    ∃ value', peer = .inr value' ∧ Observe m result value' := by
  have h : (unpack (.inr result)).1 = .inr result.1 := rfl
  obtain ⟨same, ret, post⟩ := return_inv phase h
  refine ⟨(.val [], (unpack peer).2), ?_, same, rfl, post⟩
  conv => lhs; rw [← Pool.pack_unpack peer]
  change pack ((unpack peer).1, (unpack peer).2) = _
  rw [ret]
  rfl

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
