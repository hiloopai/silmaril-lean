module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Simulation.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Bridge

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (overwrite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context (asThread_injective)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model PhaseUsing CleanupPhase)
open _root_.Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate StablePermit Keeps)
open Example18.Entry.Interleaved.FinitePools.Readers
open Concurrent (PoolSteps PoolSafe FairDiverges)

variable {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}

theorem overwrite_permit {s : Sparse.State} (permit : StablePermit p s) (value : Sparse.Scalar) :
    StablePermit p (overwrite s p.location value) :=
  ⟨⟨permit.size, ⟨value, by simp [overwrite]⟩, permit.fixedTree⟩, permit.unprotected⟩

theorem kept_permits {t s t' s' : Sparse.State}
    (held : Permits p t s) (effects : Keeps p t t' ∧ Keeps p s s') : Permits p t' s' :=
  ⟨PhaseScheduler.Peer.Reciprocal.preserve_permit effects.1 held.1,
    PhaseScheduler.Peer.Reciprocal.preserve_permit effects.2 held.2⟩

theorem effect_permits {t s t' s' : Sparse.State} (held : Permits p t s)
    (effect : Effect p v w t s t' s') : Permits p t' s' := by
  cases effect with
  | pure => exact held
  | store => exact ⟨overwrite_permit held.1 _, overwrite_permit held.2 _⟩

theorem phase_frame {pending : Source.Expr → Source.Expr → Prop} (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (phase : PhaseUsing m pending (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    PhaseUsing m pending (a, t') (b, s') := by
  cases effect with
  | pure => exact phase
  | store =>
    obtain ⟨_, oldT⟩ := held.1.allocated
    obtain ⟨_, oldS⟩ := held.2.allocated
    exact Example18.PhaseScheduler.Peer.overwrite_phase sep values oldT oldS phase

theorem cleanup_frame (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (phase : CleanupPhase m (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    CleanupPhase m (a, t') (b, s') := by
  cases effect with
  | pure => exact phase
  | store =>
    obtain ⟨_, oldT⟩ := held.1.allocated
    obtain ⟨_, oldS⟩ := held.2.allocated
    exact PhaseScheduler.Peer.overwrite_cleanup sep values oldT oldS phase

private theorem cleanup_ready (zero : m.scalarRel (.integer 0) (.integer 0))
    {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) (running : a.toResult = none) :
    ∃ out, Edge m.targetProgram (a, t) out := by
  have atA : asThread a = .inl a := by simp [asThread, running]
  have progress := Example18.PhaseScheduler.cleanup_progress zero phase atA
  have enabled := progress
  obtain ⟨_, next, step⟩ := enabled
  obtain ⟨c, edge, _⟩ := (Entry.Scheduled.activation_step_iff progress).mpr step
  exact ⟨(c, next), edge⟩

private def CallerRel (m : Model) (p : Sparse.Place) (r : Nat) (t s : Config) : Prop :=
  r = Callee.rank (asThread t.1) ∧ Permits p t.2 s.2 ∧
    CleanupPhase m (asThread t.1, t.2) (asThread s.1, s.2)

private theorem caller_advance (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    {r : Nat} {t s next : Config} (held : CallerRel m p r t s) (actual : Edge m.targetProgram t next) :
    ∃ n r' back, Trace m.sourceProgram n s back ∧ (n = 0 → r' < r) ∧ CallerRel m p r' next back ∧
      (Keeps p t.2 next.2 ∧ Keeps p s.2 back.2) := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨c, next⟩ := next
  obtain ⟨rfl, permits, phase⟩ := held
  have running := Entry.Scheduled.running_primitive actual
  have atA : asThread a = .inl a := by simp [asThread, running]
  have progress := Example18.PhaseScheduler.cleanup_progress zero phase atA
  have leaf := (Entry.Scheduled.activation_step_iff progress).mp ⟨c, actual, rfl⟩
  obtain ⟨count, peer, nextS, run, rest, bound, frame⟩ :=
    PhaseScheduler.cleanup_step_separate zero phase atA leaf
  have kept := frame p sep permits.1.unprotected permits.2.unprotected
  obtain ⟨outS, rfl, trace⟩ := Suffix.trace_of_activation run rfl
  exact ⟨count, _, (outS, nextS), trace, bound, ⟨rfl, kept_permits permits kept, rest⟩, kept⟩

private def CallerWorld (m : Model) (p : Sparse.Place) (t s : Sparse.State) : Prop :=
  Permits p t s ∧ ∃ a b, CleanupPhase m (a, t) (b, s)

private theorem caller_finish {r : Nat} {t s : Config} {v : Source.Result}
    (held : CallerRel m p r t s) (done : t.1.toResult = some v) :
    ∃ n w back, Trace m.sourceProgram n s (w.toExpr, back) ∧ CallerWorld m p t.2 back ∧ v = w ∧
      (Keeps p t.2 t.2 ∧ Keeps p s.2 back) := by
  obtain ⟨_, permits, phase⟩ := held
  obtain ⟨rfl, atS, _⟩ := Suffix.cleanup_return (v := v) phase (by simp [asThread, done])
  have eq : s.1 = (.val [] : Source.Expr) := asThread_injective atS
  exact ⟨0, .val [], s.2, ⟨eq, rfl⟩, ⟨permits, _, _, phase⟩, rfl, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩

private def caller (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0)) :
    Component m.targetProgram m.sourceProgram Eq where
  world := CallerWorld m p
  sim := {
    related := CallerRel m p
    state := fun held => ⟨held.2.1, _, _, held.2.2⟩
    finish := by
      intro _ _ _ _ held done
      obtain ⟨n, v, back, run, permits, obs, _⟩ := caller_finish held done
      exact ⟨v, n, back, run, permits, obs⟩
    ready := fun held running => cleanup_ready zero held.2.2 running
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, r, back, run, rank, rest, _⟩ := caller_advance sep zero held actual
      exact ⟨n, r, back, run, rank, rest⟩ }
  effect t s t' s' := Keeps p t t' ∧ Keeps p s s'
  advance := caller_advance sep zero
  finish := caller_finish

private def PeerRel (p : Sparse.Place) (v w : Sparse.Scalar) (r : Nat) (t s : Config) : Prop :=
  r = 0 ∧ Permits p t.2 s.2 ∧ Cycle p v w t.1 s.1

private theorem peer_never_returns {a b : Source.Expr} {value : Source.Result}
    (cycle : Cycle p v w a b) (done : a.toResult = some value) : False := by
  cases cycle <;> cases done

private theorem source_one {program : OpenCall.Program} {a b : Source.Expr} {s s' : Sparse.State}
    (edge : Entry.Scheduled.Step program s a (asThread b) s') :
    Trace program 1 (a, s) (b, s') := by
  obtain ⟨out, step, atOut⟩ := edge
  have atB : out = b := asThread_injective (b := b) atOut.symm
  subst out
  exact ⟨b, s', step, rfl, rfl⟩

private theorem peer_ready (tables : Loop.Tables m p v w)
    {r : Nat} {t s : Config} (held : PeerRel p v w r t s) :
    ∃ out, Edge m.targetProgram t out := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨_, permits, cycle⟩ := held
  have enabled : ∃ next t', Entry.Scheduled.Step m.targetProgram t a next t' := by
    cases cycle with
    | dispatch => exact ⟨_, _, Loop.dispatch tables.target t⟩
    | store => exact ⟨_, _, Loop.store (v := v) permits.1.toPermit⟩
    | bind => exact ⟨_, _, Loop.bind t⟩
  obtain ⟨_, next, out, step, _⟩ := enabled
  exact ⟨(out, next), step⟩

private theorem peer_advance (tables : Loop.Tables m p v w)
    {r : Nat} {t s next : Config} (held : PeerRel p v w r t s) (actual : Edge m.targetProgram t next) :
    ∃ n r' back, Trace m.sourceProgram n s back ∧ (n = 0 → r' < r) ∧ PeerRel p v w r' next back ∧
      Effect p v w t.2 s.2 next.2 back.2 := by
  obtain ⟨a, t⟩ := t
  obtain ⟨b, s⟩ := s
  obtain ⟨out, next⟩ := next
  obtain ⟨rfl, permits, cycle⟩ := held
  have scheduled : Entry.Scheduled.Step m.targetProgram t a (asThread out) next := ⟨out, actual, rfl⟩
  cases cycle with
  | dispatch =>
    obtain ⟨atOut, rfl⟩ := Loop.dispatch_inv tables.target scheduled
    have eq : out = Loop.body p v := asThread_injective atOut
    subst out
    exact ⟨1, 0, (_, s), source_one (a := Loop.call) (b := Loop.body p w) (Loop.dispatch tables.source s), nofun,
      ⟨rfl, permits, Cycle.store (p := p) (v := v) (w := w)⟩, .pure⟩
  | store =>
    obtain ⟨atOut, rfl⟩ := Loop.store_inv permits.1.toPermit scheduled
    have eq : out = Loop.discard := asThread_injective atOut
    subst out
    exact ⟨1, 0, (_, _), source_one (Loop.store (v := w) permits.2.toPermit), nofun,
      ⟨rfl, effect_permits permits (Effect.store (p := p) (v := v) (w := w)), .bind⟩, .store⟩
  | bind =>
    obtain ⟨atOut, rfl⟩ := Loop.bind_inv scheduled
    have eq : out = Loop.call := asThread_injective atOut
    subst out
    exact ⟨1, 0, (_, s), source_one (a := Loop.discard) (b := Loop.call) (Loop.bind s), nofun, ⟨rfl, permits, Cycle.dispatch (p := p) (v := v) (w := w)⟩, .pure⟩

private def peer (tables : Loop.Tables m p v w) : Component m.targetProgram m.sourceProgram Eq where
  world := Permits p
  sim := {
    related := PeerRel p v w
    state := fun held => held.2.1
    finish := fun held done => (peer_never_returns held.2.2 done).elim
    ready := fun held _ => peer_ready tables held
    advance := by
      intro _ _ _ _ held actual
      obtain ⟨n, r, back, run, dec, next, _⟩ := peer_advance tables held actual
      exact ⟨n, r, back, run, dec, next⟩ }
  effect t s t' s' := Permits p t s ∧ Effect p v w t s t' s'
  advance := by
    intro _ _ _ _ held actual
    obtain ⟨n, r, back, run, dec, next, effect⟩ := peer_advance tables held actual
    exact ⟨n, r, back, run, dec, next, held.2.1, effect⟩
  finish := fun held done => (peer_never_returns held.2.2 done).elim

private def absent : Component m.targetProgram m.sourceProgram Eq where
  world := fun _ _ => False
  sim := {
    related := fun _ _ _ => False
    state := False.elim
    finish := fun held => held.elim
    ready := fun held => held.elim
    advance := fun held => held.elim }
  effect := fun _ _ _ _ => False
  advance := fun held => held.elim
  finish := fun held => held.elim

def componentsWith (caller : Component m.targetProgram m.sourceProgram Eq)
    (tables : Loop.Tables m p v w) : Nat → Component m.targetProgram m.sourceProgram Eq
  | 0 => caller
  | 1 => peer tables
  | _ + 2 => absent

theorem compatibleWith (caller : Component m.targetProgram m.sourceProgram Eq)
    (tables : Loop.Tables m p v w)
    (keeps : ∀ {t s t' s'}, caller.effect t s t' s' → Keeps p t t' ∧ Keeps p s s')
    (transport : ∀ {r a b t s t' s'}, Permits p t s → Effect p v w t s t' s' →
      caller.sim.related r (a, t) (b, s) → caller.sim.related r (a, t') (b, s'))
    (transportWorld : ∀ {t s t' s'}, Effect p v w t s t' s' → caller.world t s → caller.world t' s') :
    Compatible (componentsWith caller tables) := by
  constructor
  · intro i j _ _ _ _ _ _ _ different effect held
    match i, j with
    | 0, 0 | 1, 1 => exact (different rfl).elim
    | 0, 1 => exact ⟨held.1, kept_permits held.2.1 (keeps effect), held.2.2⟩
    | 1, 0 =>
      -- The writer's effect includes the permits at its input.
      exact transport effect.1 effect.2 held
    | _ + 2, _ => exact effect.elim
    | _, _ + 2 => exact held.elim
  · intro i j _ _ _ _ different effect held
    match i, j with
    | 0, 0 | 1, 1 => exact (different rfl).elim
    | 0, 1 => exact kept_permits held (keeps effect)
    | 1, 0 => exact transportWorld effect.2 held
    | _ + 2, _ => exact effect.elim
    | _, _ + 2 => exact held.elim

theorem mixed_relatedWith (caller : Component m.targetProgram m.sourceProgram Eq)
    (tables : Loop.Tables m p v w) {a b peerT peerS : Source.Expr} {t s : Sparse.State} {rank : Nat}
    (phase : caller.sim.related rank (a, t) (b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Related (componentsWith caller tables) (fun i => if i = 0 then rank else 0)
      (physical a peerT t) (physical b peerS s) := by
  refine ⟨rfl, ?_⟩
  intro i x y atT atS
  match i with
  | 0 => exact .inl ⟨a, b, (Option.some.inj atT).symm, (Option.some.inj atS).symm, phase⟩
  | 1 => exact .inl ⟨peerT, peerS, (Option.some.inj atT).symm, (Option.some.inj atS).symm, rfl, permits, cycle⟩
  | i + 2 => simp [physical] at atT

def components (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) : Nat → Component m.targetProgram m.sourceProgram Eq :=
  componentsWith (caller sep zero) tables

theorem compatible (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) : Compatible (components sep zero tables) := by
  refine compatibleWith (caller sep zero) tables (fun h => h) ?_ ?_
  · intro _ _ _ _ _ _ _ permits effect held
    exact ⟨held.1, effect_permits permits effect, cleanup_frame sep tables.values permits held.2.2 effect⟩
  · intro _ _ _ _ effect ⟨permits, a, b, phase⟩
    exact ⟨effect_permits permits effect, a, b, cleanup_frame sep tables.values permits phase effect⟩

theorem mixed_related (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Related (components sep zero tables) (fun i => if i = 0 then Callee.rank (asThread a) else 0)
      (physical a peerT t) (physical b peerS s) :=
  mixed_relatedWith (caller sep zero) tables ⟨rfl, permits, phase⟩ permits cycle

theorem mixed_adequacy (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    let target := physical a peerT t
    let source := physical b peerS s
    (FairDiverges (Entry.Scheduled.Step m.targetProgram) target →
      FairDiverges (Entry.Scheduled.Step m.sourceProgram) source) ∧
    (∀ {schedule : List Nat} {last : Example18.Pool} {i : Nat} {value : Source.Result},
      PoolSteps (Entry.Scheduled.Step m.targetProgram) target schedule last →
      last.threads[i]? = some (.inr value) →
      ∃ js last', PoolSteps (Entry.Scheduled.Step m.sourceProgram) source js last' ∧
        last'.threads[i]? = some (.inr value)) ∧ PoolSafe (Entry.Scheduled.Step m.targetProgram) target := by
  obtain ⟨fair, returns, safe⟩ := adequacy (compatible sep zero tables) (mixed_related sep zero tables phase permits cycle)
  refine ⟨fair, ?_, safe⟩
  intro _ _ _ _ run result
  obtain ⟨js, last, _, matched, atLast, rfl⟩ := returns run result
  exact ⟨js, last, matched, atLast⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
