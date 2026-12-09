module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Aliases.Read.Termination.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Bodies.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.World

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools (PhysicalCaller CallerAdmissionFor)
open Example18.Entry.Interleaved.FinitePools.Readers (CallSteps CallAdvance ActiveReaderUsing ReaderNext)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
open PhaseScheduler (Model Slot runtimePool)
open PhaseScheduler.Peer (Policy)
open OpenCall (overwrite seq callExpr)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped (checked)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body (dispatch)
open Concurrent (PoolSafe)

private theorem g_dispatch {m : Model} {depth : Bool} {placesG : Sparse.Place → Prop}
    (g : GCertificateAt m.targetProgram m.sourceProgram m.argGT m.argGS placesG m.allowed m.scalarRel depth) :
    AtGAt m placesG depth (callExpr "g" m.argGT) (callExpr "g" m.argGS) := by
  rcases g with body | ⟨_, _, target, source, atT, atS⟩
  · exact .certified body .dispatch
  · exact .emptyCall target source atT atS

private theorem g_pure {m : Model} {depth : Bool} {placesG : Sparse.Place → Prop} {t s : Sparse.State}
    {eT eS a b : Source.Expr} (held : ActiveReaderUsing m placesG t s)
    (target : Source.PrimStep (Allocation.Head m.targetProgram) (seq eT m.restGT) t a t [])
    (source : Source.PrimStep (Allocation.Head m.sourceProgram) (seq eS m.restGS) s b s [])
    (ct : Scheduled.Read.FiniteCodeAt depth eT) (cs : Scheduled.Read.FiniteCodeAt depth eS)
    (after : ReaderNext (AtGAt m placesG depth) m.restGT m.restGS (asThread a) (asThread b)) :
    CallAdvance m (AtGAt m placesG depth) (ActiveReaderUsing m placesG) m.restGT m.restGS eT eS t s := by
  have codeT : Scheduled.Read.FiniteCodeAt depth (seq eT m.restGT) :=
    ⟨ct, Scheduled.Read.after_g_codeAt depth m.cell m.call true⟩
  have codeS : Scheduled.Read.FiniteCodeAt depth (seq eS m.restGS) :=
    ⟨cs, Scheduled.Read.after_g_codeAt depth m.cell m.call false⟩
  obtain ⟨stepT, unique⟩ := checked [] target
  have stepS := (checked [] source).1
  exact Readers.pure_advance held ⟨_, _, Scheduled.Read.finite_coveredAt codeT stepT,
    fun actual => unique ((Scheduled.activation_step_iff ⟨_, _, Scheduled.Read.finite_coveredAt codeT stepT⟩).mpr actual),
    Scheduled.Read.finite_coveredAt codeS stepS, after⟩

private theorem g_next {m : Model} {depth : Bool} {placesG : Sparse.Place → Prop} {eT eS : Source.Expr}
    {t s : Sparse.State} (storeSite : ∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p) (held : ActiveReaderUsing m placesG t s)
    (child : depth = true → Callee.Read.ChildCertificate m.targetProgram m.sourceProgram placesG m.allowed m.scalarRel)
    (pending : AtGAt m placesG depth eT eS) :
    CallAdvance m (AtGAt m placesG depth) (ActiveReaderUsing m placesG) m.restGT m.restGS eT eS t s := by
  cases pending with
  | certified certificate body =>
    obtain ⟨_, _, _, _, target, unique, source, after, newFrame, keep⟩ :=
      Bodies.advance (Or.inr rfl) certificate child
        (Scheduled.Read.after_g_codeAt depth _ _ true) (Scheduled.Read.after_g_codeAt depth _ _ false)
        rfl rfl held.held.world.framed.related held.g held.held.world.writes held
        (fun {q} _ _ _ _ allowed values atT atS =>
          Readers.overwrite_active_sites (storeSite q allowed) values atT atS held) body
    refine ⟨_, _, _, _, target, unique, source, ?_, newFrame, keep⟩
    cases after with
    | same next => exact .same (.certified certificate next)
    | done => exact .done
  | emptyCall atT atS applyT applyS =>
    have target := dispatch (rest := m.restGT) (s := t) (arg := m.argGT) atT
    have source := dispatch (rest := m.restGS) (s := s) (arg := m.argGS) atS
    rw [applyT] at target
    rw [applyS] at source
    exact g_pure held target source (Scheduled.Read.outer_call_code depth (Or.inr rfl) m.argGT)
      (Scheduled.Read.outer_call_code depth (Or.inr rfl) m.argGS) (.same .emptyResult)
  | emptyResult =>
    have bindEmpty {program : OpenCall.Program} (state : Sparse.State) (rest : Source.Expr) :
        Source.PrimStep (Allocation.Head program) (seq (.val []) rest) state rest state [] :=
      ⟨[], _, _, rfl, rfl, .entry (.copyBind (.bind (r := .val []) rfl))⟩
    exact g_pure held (bindEmpty t m.restGT) (bindEmpty s m.restGS) trivial trivial .done

theorem tail_callerAt {m : Model} {depth : Bool} {placesF placesG : Sparse.Place → Prop}
    (g : GCertificateAt m.targetProgram m.sourceProgram m.argGT m.argGS placesG m.allowed m.scalarRel depth)
    (child : depth = true → Callee.Read.ChildCertificate m.targetProgram m.sourceProgram placesG m.allowed m.scalarRel)
    (storeSite : ∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    PhysicalCaller m (TailAt m placesF placesG depth) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) := by
  apply Readers.physical_caller
  refine ⟨fun q h => (storeSite q h).protectedBlock, zero, g_dispatch g, ?_, fun held pending _ => g_next storeSite (child := child) held pending⟩
  intro _ _ _ _ _ impossible
  exact impossible.elim

theorem tail_caller {m : Model} {placesF placesG : Sparse.Place → Prop}
    (g : GCertificate m.targetProgram m.sourceProgram m.argGT m.argGS placesG m.allowed m.scalarRel)
    (storeSite : ∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p)
    (zero : m.scalarRel (.integer 0) (.integer 0)) :
    PhysicalCaller m (Tail m placesF placesG) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) :=
  tail_callerAt g (fun impossible => Bool.noConfusion impossible) storeSite zero

private theorem overwrite_local {m : Model} {placesF placesG : Sparse.Place → Prop} {t s : Slot}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (policy : Policy m p) (values : m.scalarRel v w)
    (atT : t.2.heap p.location = some oldT) (atS : s.2.heap p.location = some oldS)
    (localPhase : Local m placesF placesG t s) :
    Local m placesF placesG (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) := by
  cases localPhase with
  | dispatch held => exact .dispatch (Readers.overwrite_reserved_sites policy.toSeparate values atT atS held)
  | opening args held => exact .opening args (Readers.overwrite_reserved_sites policy.toSeparate values atT atS held)
  | child stage held => exact .child stage (overwrite_open policy.toSeparate values atT atS held)
  | resume result held => exact .resume result (Readers.overwrite_reserved_sites policy.toSeparate values atT atS held)
  | result value held => exact .result value (Readers.overwrite_reserved_sites policy.toSeparate values atT atS held)

theorem caller {m : Model} {placesF placesG : Sparse.Place → Prop} (programs : Programs m placesF placesG) :
    PhysicalCaller m (Phase m placesF placesG) (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) where
  progress phase running safe := by
    rcases phase with localPhase | tail
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, step, _⟩ := advance programs localPhase running atS
      exact ⟨_, _, step⟩
    · exact (tail_caller programs.g programs.storeSite programs.zero).progress tail running safe
  step phase running safe actual := by
    rcases phase with localPhase | tail
    · obtain ⟨_, atS⟩ := source_running localPhase
      obtain ⟨_, _, _, _, _, unique, source, linked, keep⟩ := advance programs localPhase running atS
      obtain ⟨rfl, rfl⟩ := unique actual
      exact ⟨1, _, _, atS.symm ▸ .cons source .refl, linked, nofun, fun p _ hp _ _ => keep p hp⟩
    · obtain ⟨n, peer, s', run, after, rank, keep⟩ := (tail_caller programs.g programs.storeSite programs.zero).step tail running safe actual
      exact ⟨n, peer, s', run, .inr after, rank, keep⟩
  overwrite _ policy values atT atS phase := by
    rcases phase with localPhase | tail
    · exact .inl (overwrite_local policy values atT atS localPhase)
    · exact .inr ((tail_caller programs.g programs.storeSite programs.zero).overwrite trivial policy values atT atS tail)
  returned phase result := by
    rcases phase with localPhase | tail
    · cases localPhase <;> cases result
    · exact (tail_caller programs.g programs.storeSite programs.zero).returned tail result

theorem physical_admission {m : Model} {peerRel : Example18.Entry.Interleaved.FinitePools.Footprint → Thread → Thread → Prop} :
    CallerAdmissionFor m peerRel (fun _ => True)
      (fun s => PoolSafe (Scheduled.Step m.sourceProgram) (runtimePool s)) where
  entry := by intros; trivial
  closes := by intros; trivial
  callerSafe _ safe found := Example18.Entry.Interleaved.FinitePools.project_safe found safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped
