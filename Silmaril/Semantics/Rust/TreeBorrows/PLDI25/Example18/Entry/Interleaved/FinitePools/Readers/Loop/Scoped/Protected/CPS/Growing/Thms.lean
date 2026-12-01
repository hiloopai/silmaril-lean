module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Replay
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Adapter
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Regression

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing

open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Callee.Read.Scoped.Protected.Nested (Scope)
open PhaseScheduler (Model Slot)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (ReplayNoFork)
open PhaseScheduler.Peer (Keeps Unprotected StablePermit)
open PhaseScheduler.Peer.Adapter (Observes physicalRank)
open OpenCall (overwrite)

/-- Project the original fixed-pool relation at slot zero and retain its entry countdown when present. -/
theorem of_fixed {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {spin : Sparse.Place} {v w : Sparse.Scalar} {fs : List Footprint} {t s : Pool}
    (related : CPS.Related m plan reads spin v w fs t s) :
    (∃ n, AtPrefix m plan reads (n + 1) t s) ∨ At m plan reads t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.of_fixed
    related

/-- Consume the zero-length literal-entry witness on the actual pools. -/
theorem at_handoff {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (remaining : AtPrefix m plan reads 0 t s) : At m plan reads t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.at_handoff
    remaining

/-- Use the restored empty-stack frame at the exact activation continuation. -/
theorem activation {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (frame : Frame m plan reads [] [] t.state s.state)
    (atT : t.threads[0]? = some (asThread m.restFT))
    (atS : s.threads[0]? = some (asThread m.restFS)) :
    At m plan reads t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.activation
    frame atT atS

/-- Certified source tables exclude caller forks from literal InitCall in any shared state. -/
theorem literal_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    (programs : Programs m plan reads) (state : Sparse.State) (old : Sparse.NumericTag) :
    ReplayNoFork m.sourceProgram (Scheduled.initial state m.loc old m.argFS m.argGS false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.literal_replay_no_fork programs state old

/-- The certified caller syntax excludes forks on every source replay, even when
started with a replaced shared state and the same caller expression. -/
theorem phase_replay_in_state {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} (programs : Programs m plan reads) (phase : Phase m plan reads t s)
    (state : Sparse.State) : ReplayNoFork m.sourceProgram (s.1, state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.phase_replay_in_state programs phase state

/-- Every actual source singleton replay at an entry cut follows the remaining
certified edges while in the prefix and inherits closure at the handoff. -/
theorem prefix_replay_no_fork {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Slot} {n : Nat} (programs : Programs m plan reads) (pre : PrefixPairFor m (Phase m plan reads) n t s) :
    ReplayNoFork m.sourceProgram s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.prefix_replay_no_fork programs pre

/-- Supply the scheduler's replay premise from its actual slot-zero phase. -/
theorem ordinary_replay {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} (programs : Programs m plan reads) (caller : At m plan reads t s) :
    OrdinaryReplay m s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.ordinary_replay programs caller

/-- Supply the same premise at any certified prefix cut, including
cuts transported across a permitted peer overwrite. -/
theorem ordinary_replay_prefix {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s : Pool} {n : Nat} (programs : Programs m plan reads) (caller : AtPrefix m plan reads n t s) :
    OrdinaryReplay m s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.ordinary_replay_prefix programs caller

/-- Lift CPS progress to slot zero under growing source safety and ordinary replay closure. -/
theorem progress {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool} {e : Source.Expr}
    (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (ordinary : OrdinaryReplay m s)
    (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.progress
    programs caller safe ordinary running

/-- Match any actual slot-zero selection with the existing strict rank decrease when the source omits it. -/
theorem step {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s t' : Pool}
    {spawned : List Source.Expr} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (ordinary : OrdinaryReplay m s)
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      At m plan reads t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, Away plan p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.step
    programs caller safe ordinary actual

/-- At a certified phase, growing source safety suffices for actual caller progress. -/
theorem progress_of_safe {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {e : Source.Expr} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (running : t.threads[0]? = some (.inl e)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  progress programs caller safe (ordinary_replay programs caller) running

/-- Match any certified caller selection using growing source safety and the
derived ordinary replay closure at the current source state. -/
theorem step_of_safe {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s t' : Pool}
    {spawned : List Source.Expr} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ n s', Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      At m plan reads t' s' ∧ (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, Away plan p → PhaseScheduler.Peer.Policy m p → Unprotected p t.state → Unprotected p s.state →
        Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  step programs caller safe (ordinary_replay programs caller) actual

/-- The finite CPS residual supplies enabled slot-zero progress directly. -/
theorem local_progress {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {eT eS : Source.Expr} (programs : Programs m plan reads)
    (atT : t.threads[0]? = some (.inl eT))
    (localPhase : Local m plan reads (.inl eT, t.state) (.inl eS, s.state)) :
    ∃ t', Fork.Step m.targetProgram t 0 [] t' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.local_progress
    programs atT localPhase

/-- Match a selected CPS residual with one physical source selection before the activation tail. -/
theorem local_step {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s t' : Pool}
    {eT eS : Source.Expr} {spawned : List Source.Expr} (programs : Programs m plan reads)
    (atT : t.threads[0]? = some (.inl eT)) (atS : s.threads[0]? = some (.inl eS))
    (localPhase : Local m plan reads (.inl eT, t.state) (.inl eS, s.state))
    (actual : Fork.Step m.targetProgram t 0 spawned t') :
    spawned = [] ∧ ∃ s', Fork.Step m.sourceProgram s 0 [] s' ∧ At m plan reads t' s' ∧
      (∀ i, i ≠ 0 → t'.threads[i]? = t.threads[i]? ∧ s'.threads[i]? = s.threads[i]?) ∧
      ∀ p, Away plan p → Keeps p t.state t'.state ∧ Keeps p s.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.local_step
    programs atT atS localPhase actual

/-- Read the published value and parent exit at the actual returned pools. -/
theorem returns_observed {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {v : Source.Result} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (found : t.threads[0]? = some (.inr v)) :
    s.threads[0]? = some (.inr (.val [])) ∧ Observes m 0 t v s (.val []) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.returns_observed
    programs caller found

/-- Transport the CPS caller across a certified disjoint paired overwrite. -/
theorem peer_overwrite {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar} (programs : Programs m plan reads)
    (caller : At m plan reads t s) (apart : Away plan p) (policy : PhaseScheduler.Peer.Policy m p)
    (values : m.scalarRel v w) (atT : t.state.heap p.location = some oldT)
    (atS : s.state.heap p.location = some oldS) :
    At m plan reads { t with state := overwrite t.state p.location v } { s with state := overwrite s.state p.location w } :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.peer_overwrite
    programs caller apart policy values atT atS

/-- Apply a certified peer effect on physical pools whose caller lookups are unchanged. -/
theorem peer_effect {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {t s t' s' : Pool} {fp : Footprint} (programs : Programs m plan reads) (caller : At m plan reads t s)
    (lookupT : t'.threads[0]? = t.threads[0]?) (lookupS : s'.threads[0]? = s.threads[0]?)
    (allowed : ∀ p ∈ fp, Away plan p ∧ PhaseScheduler.Peer.Policy m p)
    (permitT : Permits fp t.state) (permitS : Permits fp s.state)
    (actual : PeerEffect m.scalarRel fp t.state s.state t'.state s'.state) :
    At m plan reads t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.peer_effect
    programs caller lookupT lookupS allowed permitT permitS actual

/-- The existing slot-zero phase survives peer replacement and append with identical shared states. -/
theorem peer_append {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Pool}
    (caller : At m plan reads t s) (jT jS : Nat) (nextT nextS : Thread) (spawnedT spawnedS : List Source.Expr) :
    At m plan reads (Fork.replaceAndAppend t (jT + 1) nextT t.state spawnedT)
      (Fork.replaceAndAppend s (jS + 1) nextS s.state spawnedS) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.peer_append
    caller jT jS nextT nextS spawnedT spawnedS

/-- Consume the existing paired birth certificate at a positive peer index. -/
theorem peer_birth {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {program : OpenCall.Program}
    {t s t' s' : Pool} {j : Nat} {child : Fork.Family.Plan}
    (caller : At m plan reads t s) (birth : Fork.Family.Birth program (j + 1) child t s t' s') :
    At m plan reads t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.peer_birth
    caller birth

/-- Check a paired birth, paired disjoint store, and selected inner close with three live scopes. -/
theorem three_scope_peer_close {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {inner middle outer : Scope} {t s : Sparse.State} {p : Sparse.Place} {v w : Sparse.Scalar}
    (programs : Programs m plan reads) (frame : Frame m plan reads [inner, middle, outer] [] t s)
    (apart : Away plan p) (policy : PhaseScheduler.Peer.Policy m p) (values : m.scalarRel v w)
    (permitT : StablePermit p t) (permitS : StablePermit p s) :
    ThreeScopePeerClose m plan reads inner middle outer t s p v w :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.three_scope_peer_close
    programs frame apart policy values permitT permitS

/-- Source singleton replay remains fork-free with the depth-indexed active callee. -/
theorem phase_replay_in_stateAt {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    {t s : Slot} (programs : ProgramsAt m plan reads depth) (phase : PhaseAt m plan reads depth t s)
    (state : Sparse.State) : ReplayNoFork m.sourceProgram (s.1, state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.phase_replay_in_state programs phase state

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing
