module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Aliases.Phase
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.ReadStep
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Frames

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18 hiding Step
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (Caller PhysicalCaller)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools (lift_local lift_step)
open Example18.Entry.Interleaved.FinitePools.Readers
open PhaseScheduler (Model Slot ActivationExpr PostExit runtimePool)
open PhaseScheduler.Aliases (afterStore atStore)
open PhaseScheduler.Peer (Policy Separate Keeps Unprotected)
open OpenCall (seq overwrite)
open Concurrent (LocalSteps Reducible PoolSafe)

variable {f g : Source.Expr → Source.Expr → Prop} {sitesF sitesG : Sparse.Place → Prop}

private theorem activation_store {m : Model} {t s : Sparse.State}
    (programs : CallSteps m f g sitesF sitesG) (held : ReservedReadersUsing m sitesF sitesG t s)
    (ready : Reducible (Activation.Step m.sourceProgram) s (atStore m false)) :
    let target := Activation.activatedCousinState t m.loc m.root m.via 0
    let source := Activation.activatedCousinState s m.loc m.root m.via 10
    Activation.Step m.targetProgram t (atStore m true) (.inl (afterStore m true)) target ∧
    Activation.Step m.sourceProgram s (atStore m false) (.inl (afterStore m false)) source ∧
    ActiveReaderUsing m sitesG target source := by
  obtain ⟨_, _, actual⟩ := ready
  obtain ⟨rfl, rfl, stepT, framed, _, owned, cleanup, zero⟩ :=
    Activation.cousin_store_of_step (programT := m.targetProgram) m.atGT m.atGS
      held.held.world.framed held.held.targetWF held.held.cleanup held.held.targetTree held.held.sourceTree actual
  have writes p (allowed : m.allowed p) :=
    Scheduled.preserve_public_store (m := m) (held.held.world.writes p allowed) (programs.otherBlock p allowed)
  exact ⟨stepT, actual, ⟨⟨⟨framed, writes⟩, owned, cleanup, zero, held.held.size⟩,
    fun p hp => ⟨Scheduled.preserve_public_store (m := m) (held.g p hp).store (held.g p hp).separate,
      (held.g p hp).separate⟩⟩⟩

theorem progress {m : Model} {t s : Slot} {e : Source.Expr}
    (programs : CallSteps m f g sitesF sitesG) (phase : PhaseUsing m f g sitesF sitesG t s) (running : t.1 = .inl e)
    (ready : s.1 = .inl (atStore m false) →
      Reducible (Activation.Step m.sourceProgram) s.2 (atStore m false))
    (readyG : ∀ {body}, s.1 = .inl (seq body m.restGS) →
      Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS)) :
    Reducible (Activation.Step m.targetProgram) t.2 e := by
  cases phase with
  | f pending held =>
    cases running
    obtain ⟨_, _, _, _, step, _⟩ := programs.nextF held pending
    exact ⟨_, _, step⟩
  | copy held =>
    cases running
    exact ⟨_, _, (Aliases.framed_loads held.held).1⟩
  | deref held =>
    cases running
    exact ⟨_, _, (Aliases.framed_loads held.held).2.2.1⟩
  | write held =>
    cases running
    have ready := ready rfl
    exact ⟨_, _, (activation_store programs held ready).1⟩
  | discard =>
    cases running
    exact ⟨_, _, PhaseScheduler.Steps.let_step _ _⟩
  | g pending held =>
    cases running
    obtain ⟨_, _, _, _, step, _⟩ := programs.nextG held pending (readyG rfl)
    exact ⟨_, _, step⟩
  | cleanup phase => exact PhaseScheduler.cleanup_progress programs.zero phase running

theorem match_step_using {m : Model} {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    {effect : Sparse.State → Sparse.State → Sparse.State → Sparse.State → Prop}
    (programs : CallSteps m f g sitesF sitesG)
    (exactFrame : ∀ {t s t' s'}, (∀ p, Separate m p → Unprotected p t → Unprotected p s →
      Keeps p t t' ∧ Keeps p s s') → effect t s t' s')
    (nextF : ∀ {a b t s}, ReservedReadersUsing m sitesF sitesG t s → f a b →
      CallAdvanceUsing m f (ReservedReadersUsing m sitesF sitesG) effect m.restFT m.restFS a b t s)
    (nextG : ∀ {a b t s}, ActiveReaderUsing m sitesG t s → g a b →
      Reducible (Scheduled.Step m.sourceProgram) s (seq b m.restGS) →
      CallAdvanceUsing m g (ActiveReaderUsing m sitesG) effect m.restGT m.restGS a b t s)
    (phase : PhaseUsing m f g sitesF sitesG t s) (running : t.1 = .inl e)
    (ready : s.1 = .inl (atStore m false) →
      Reducible (Activation.Step m.sourceProgram) s.2 (atStore m false))
    (readyG : ∀ {body}, s.1 = .inl (seq body m.restGS) →
      Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      PhaseUsing m f g sitesF sitesG (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      effect t.2 s.2 t' s' := by
  cases phase with
  | f pending held =>
    cases running
    obtain ⟨_, _, _, _, _, unique, source, after, heldAfter, keeps⟩ := nextF held pending
    obtain ⟨rfl, rfl⟩ := unique actual
    refine ⟨1, _, _, .cons source .refl, ?_, nofun, keeps⟩
    cases after with
    | same next => exact .f next heldAfter
    | done => exact .copy heldAfter
  | copy held =>
    cases running
    obtain ⟨checkT, checkS, _, _⟩ := Aliases.framed_loads held.held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.copy (cell := m.cell) (rest := m.atGT)) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .deref held, nofun, exactFrame (fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)⟩
  | deref held =>
    cases running
    obtain ⟨_, _, checkT, checkS⟩ := Aliases.framed_loads held.held
    obtain ⟨_, rfl, rfl⟩ := PhaseScheduler.Steps.activation_step
      (ActivationExpr.deref (cell := m.cell) (rest := m.atGT) [.pointer m.loc m.via]) rfl actual checkT
    exact ⟨1, _, _, .cons checkS .refl, .write held, nofun, exactFrame (fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)⟩
  | write held =>
    cases running
    obtain ⟨checkT, source, active⟩ := activation_store programs held (ready rfl)
    obtain ⟨rfl, rfl⟩ := Activation.literal_store_deterministic actual checkT
    exact ⟨1, _, _, .cons source .refl, .discard active, nofun,
      exactFrame (fun _ sep _ _ => ⟨Aliases.keeps_cousin_store sep.protectedBlock 0,
        Aliases.keeps_cousin_store sep.protectedBlock 10⟩)⟩
  | discard held =>
    cases running
    obtain ⟨rfl, rfl⟩ := PhaseScheduler.Steps.let_step_inv actual
    exact ⟨1, _, _, .cons (PhaseScheduler.Steps.let_step _ _) .refl, .g programs.dispatchG held,
      nofun, exactFrame (fun _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)⟩
  | g pending held =>
    cases running
    obtain ⟨_, _, _, _, _, unique, source, after, heldAfter, keeps⟩ := nextG held pending (readyG rfl)
    obtain ⟨rfl, rfl⟩ := unique actual
    refine ⟨1, _, _, .cons source .refl, ?_, nofun, keeps⟩
    cases after with
    | same next => exact .g next heldAfter
    | done => exact .cleanup (.cleanup heldAfter.held)
  | cleanup phase =>
    obtain ⟨n, peer, source, run, after, rank, keeps⟩ :=
      PhaseScheduler.cleanup_step_separate programs.zero phase running actual
    exact ⟨n, peer, source, run, .cleanup after, rank, exactFrame keeps⟩

private theorem match_step {m : Model} {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (programs : CallSteps m f g sitesF sitesG) (phase : PhaseUsing m f g sitesF sitesG t s) (running : t.1 = .inl e)
    (ready : s.1 = .inl (atStore m false) →
      Reducible (Activation.Step m.sourceProgram) s.2 (atStore m false))
    (readyG : ∀ {body}, s.1 = .inl (seq body m.restGS) →
      Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS))
    (actual : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      PhaseUsing m f g sitesF sitesG (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      ∀ p, Policy m p → Unprotected p t.2 → Unprotected p s.2 → Keeps p t.2 t' ∧ Keeps p s.2 s' :=
  match_step_using (effect := fun t s t' s' =>
    ∀ p, Policy m p → Unprotected p t → Unprotected p s → Keeps p t t' ∧ Keeps p s s')
    programs (fun exactFrame p policy => exactFrame p policy.toSeparate)
    (fun held pending => by
      obtain ⟨a, b, t', s', target, unique, source, next, after, keep⟩ := programs.nextF held pending
      exact ⟨a, b, t', s', target, unique, source, next, after, fun p policy _ _ => keep p policy⟩)
    (fun held pending ready => by
      obtain ⟨a, b, t', s', target, unique, source, next, after, keep⟩ := programs.nextG held pending ready
      exact ⟨a, b, t', s', target, unique, source, next, after, fun p policy _ _ => keep p policy⟩)
    phase running ready readyG actual

theorem overwrite_reserved_sites {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : ReservedReadersUsing m sitesF sitesG t s) :
    ReservedReadersUsing m sitesF sitesG (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨Aliases.overwrite_reserved_separate sep values atT atS held.held,
    fun q hq => overwrite_read atT atS (held.f q hq), fun q hq => overwrite_read atT atS (held.g q hq)⟩

theorem overwrite_active_sites {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS)
    (held : ActiveReaderUsing m sitesG t s) :
    ActiveReaderUsing m sitesG (overwrite t p.location v) (overwrite s p.location w) :=
  ⟨PhaseScheduler.Peer.overwrite_active sep values atT atS held.held,
    fun q hq => overwrite_read atT atS (held.g q hq)⟩

theorem overwrite_phase_separate {m : Model} {p : Sparse.Place} {t s : Slot}
    {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m f g sitesF sitesG t s) :
    PhaseUsing m f g sitesF sitesG (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases phase with
  | f pending held => exact .f pending (overwrite_reserved_sites sep values allocatedT allocatedS held)
  | copy held => exact .copy (overwrite_reserved_sites sep values allocatedT allocatedS held)
  | deref held => exact .deref (overwrite_reserved_sites sep values allocatedT allocatedS held)
  | write held => exact .write (overwrite_reserved_sites sep values allocatedT allocatedS held)
  | discard held => exact .discard (overwrite_active_sites sep values allocatedT allocatedS held)
  | g pending held => exact .g pending (overwrite_active_sites sep values allocatedT allocatedS held)
  | cleanup phase =>
    exact .cleanup (PhaseScheduler.Peer.overwrite_cleanup sep values allocatedT allocatedS phase)

theorem overwrite_phase {m : Model} {p : Sparse.Place} {t s : Slot}
    {v w oldT oldS : Sparse.Scalar}
    (policy : Policy m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m f g sitesF sitesG t s) :
    PhaseUsing m f g sitesF sitesG (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) :=
  overwrite_phase_separate policy.toSeparate values allocatedT allocatedS phase

private theorem returned {m : Model} {t s : Slot} {v : Source.Result}
    (phase : PhaseUsing m f g sitesF sitesG t s) (hasReturned : t.1 = .inr v) :
    v = .val [] ∧ s.1 = .inr (.val []) ∧ PostExit m t.2 s.2 := by
  cases phase with
  | cleanup phase =>
    cases phase with
    | returned post =>
      cases hasReturned
      exact ⟨rfl, rfl, post⟩
    | _ => cases hasReturned
  | _ => cases hasReturned

theorem callerUsing {m : Model} (programs : CallSteps m f g sitesF sitesG) :
    Caller m (PhaseUsing m f g sitesF sitesG) := by
  have readyG {s : Slot} {body : Source.Expr}
      (safe : PoolSafe (Activation.Step m.sourceProgram) (runtimePool s))
      (source : s.1 = .inl (seq body m.restGS)) :
      Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS) := by
    obtain ⟨_, _, actual⟩ := safe .refl (i := 0) (congrArg some source)
    exact ⟨_, _, lift_step actual⟩
  exact ⟨fun phase running safe => progress programs phase running
      (fun equal => safe .refl (i := 0) (congrArg some equal)) (readyG safe),
    fun phase running safe => match_step programs phase running
      (fun equal => safe .refl (i := 0) (congrArg some equal)) (readyG safe), overwrite_phase, returned⟩

theorem store_ready {m : Model} {s : Slot}
    (safe : PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
    (atWrite : s.1 = .inl (atStore m false)) :
    Reducible (Activation.Step m.sourceProgram) s.2 (atStore m false) := by
  obtain ⟨_, _, physical⟩ := safe .refl (i := 0) (congrArg some atWrite)
  have code : Scheduled.Read.FiniteCode (atStore m false) :=
    ⟨⟨trivial, trivial⟩, Scheduled.Read.outer_call_code false (Or.inr rfl) m.argGS,
      Scheduled.Read.after_g_code m.cell m.call false⟩
  exact ⟨_, _, Scheduled.Read.finite_covered code physical⟩

theorem physical_caller {m : Model} (programs : CallSteps m f g sitesF sitesG) :
    PhysicalCaller m (PhaseUsing m f g sitesF sitesG)
      (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) := by
  have readyG {s : Slot} {body : Source.Expr} (safe : PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s))
      (found : s.1 = .inl (seq body m.restGS)) :
      Reducible (Scheduled.Step m.sourceProgram) s.2 (seq body m.restGS) :=
    safe .refl (i := 0) (congrArg some found)
  refine ⟨?_, ?_, fun _ => overwrite_phase, returned⟩
  · intro _ _ _ phase running safe
    obtain ⟨_, _, edge⟩ := progress programs phase running (store_ready safe) (readyG safe)
    exact ⟨_, _, lift_step edge⟩
  · intro _ _ _ _ _ phase running safe actual
    have ready := store_ready safe
    obtain ⟨n, peer, s', run, after, rank, keeps⟩ := match_step programs phase running ready (readyG safe)
      ((Scheduled.activation_step_iff (progress programs phase running ready (readyG safe))).mp actual)
    exact ⟨n, peer, s', lift_local run, after, rank, fun p _ => keeps p⟩

theorem pure_advance {m : Model} {pending : Source.Expr → Source.Expr → Prop}
    {frame : Sparse.State → Sparse.State → Prop} {restT restS eT eS : Source.Expr} {t s : Sparse.State}
    (held : frame t s) (step : ReaderAdvance m.targetProgram m.sourceProgram pending restT restS eT eS t s) :
    CallAdvance m pending frame restT restS eT eS t s := by
  obtain ⟨_, _, target, unique, source, after⟩ := step
  exact ⟨_, _, _, _, target, unique, source, after, held, fun _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

theorem caller {m : Model} {pF pG : Sparse.Place} (programs : Programs m pF pG) :
    Caller m (Phase m pF pG) := by
  apply callerUsing
  refine ⟨programs.otherBlock, programs.zero, .dispatch, ?_, ?_⟩
  · intro _ _ _ _ held pending
    apply pure_advance held
    exact reader_next (Or.inl rfl) programs.target.installedF programs.source.installedF
      (Scheduled.Read.after_f_code _ _ _ true) (Scheduled.Read.after_f_code _ _ _ false)
      rfl rfl held.held.world.framed.related (held.f pF rfl) pending
  · intro _ _ _ _ held pending _
    apply pure_advance held
    exact reader_next (Or.inr rfl) programs.target.installedG programs.source.installedG
      (Scheduled.Read.after_g_code _ _ true) (Scheduled.Read.after_g_code _ _ false)
      rfl rfl held.held.world.framed.related (held.g pG rfl) pending

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers
