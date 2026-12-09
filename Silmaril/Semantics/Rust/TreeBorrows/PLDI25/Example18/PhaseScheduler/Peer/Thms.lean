module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.State

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer

open OpenCall (Program overwrite seq)

/-- Activation, publication and call erasure keep a separated peer byte public. -/
theorem public_after {m : Model} {p : Sparse.Place} (sep : Separate m p) :
    (¬ m.activeView.privateAt m.owners p.location) ∧
    (¬ m.publicView.privateAt (m.owners.emptyPayload m.call) p.location) ∧
    (¬ m.publicView.privateAt ((m.owners.emptyPayload m.call).erase m.call) p.location) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.public_after sep

/-- Activation transports across the peer overwrite and retains its byte
and operational write permit. -/
theorem transport_activation {program : Program} {m : Model} {p : Sparse.Place}
    {start finish : Sparse.State} {first last : Thread} {n : Nat} (value : Sparse.Scalar)
    (sep : Separate m p) (permit : Permit p start)
    (steps : Concurrent.LocalSteps (Activation.TraceStep program m.cell m.loc) n first start last finish) :
    Concurrent.LocalSteps (Activation.TraceStep program m.cell m.loc) n
      first (overwrite start p.location value) last (overwrite finish p.location value) ∧
      finish.heap p.location = start.heap p.location ∧ Permit p finish :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.transport_activation value sep permit steps

/-- Paired overwrites of the separated public byte transport the actual
phase evidence, including unfinished activation traces. -/
theorem overwrite_phase {m : Model} {pending : Source.Expr → Source.Expr → Prop} {p : Sparse.Place} {t s : Slot} {v w oldT oldS : Sparse.Scalar}
    (sep : Separate m p) (values : m.scalarRel v w)
    (allocatedT : t.2.heap p.location = some oldT) (allocatedS : s.2.heap p.location = some oldS)
    (phase : PhaseUsing m pending t s) :
    PhaseUsing m pending (t.1, overwrite t.2 p.location v) (s.1, overwrite s.2 p.location w) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.overwrite_phase sep values allocatedT allocatedS phase

/-- The literal peer write takes a concrete step to the poison let and
updates its heap byte. -/
theorem store_step {program : Program} {p : Sparse.Place} {s : Sparse.State}
    (v : Sparse.Scalar) (rest : Source.Expr) (permit : Permit p s) :
    Activation.Step program s (seq (Callee.store p v) rest)
      (.inl (seq (.val [.poison]) rest)) (overwrite s p.location v) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.store_step v rest permit

/-- Every actual reduction of the peer write has exactly this effect. -/
theorem store_inv {program : Program} {p : Sparse.Place} {s s' : Sparse.State}
    {v : Sparse.Scalar} {rest : Source.Expr} {next : Thread} (permit : Permit p s)
    (step : Activation.Step program s (seq (Callee.store p v) rest) next s') :
    next = .inl (seq (.val [.poison]) rest) ∧ s' = overwrite s p.location v :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.store_inv permit step

/-- Match every target peer step with exactly one source step. The main
slot retains its phase. The peer rank strictly decreases and both heaps
are unchanged away from the written byte. -/
theorem match_step {m : Model} {p : Sparse.Place} {t s : Slot}
    {e : Source.Expr} {peer next : Thread} {t' : Sparse.State}
    (sep : Separate m p) (targetPermit : Permit p t.2) (sourcePermit : Permit p s.2)
    (phase : Phase m t s) (related : Related m.scalarRel p (.inl e) peer)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ peer' s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) 1 peer s.2 peer' s' ∧
      Related m.scalarRel p next peer' ∧ Phase m (t.1, t') (s.1, s') ∧
      Permit p t' ∧ Permit p s' ∧ Callee.rank next < Callee.rank (.inl e) ∧
      (∀ l, l ≠ p.location → t'.heap l = t.2.heap l ∧ s'.heap l = s.2.heap l) ∧
      t'.blocks = t.2.blocks ∧ s'.blocks = s.2.blocks ∧ t'.calls = t.2.calls ∧ s'.calls = s.2.calls :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.match_step sep targetPermit sourcePermit phase related step

/-- A running peer has a concrete step at index one. -/
theorem pool_progress {m : Model} {p : Sparse.Place} {target source : Pool} {e : Source.Expr}
    (related : RelatedPools m p target source) (running : target.threads[1]? = some (.inl e)) :
    ∃ target', Concurrent.PoolStep (Activation.Step m.targetProgram) target 1 target' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.pool_progress related running

/-- Match a concrete scheduling step at the peer index while preserving
the main expressions and their phase in the updated shared state. -/
theorem match_pool_step {m : Model} {p : Sparse.Place} {target source target' : Pool}
    (sep : Separate m p) (related : RelatedPools m p target source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target 1 target') :
    ∃ source', Concurrent.PoolStep (Activation.Step m.sourceProgram) source 1 source' ∧
      RelatedPools m p target' source' ∧
      target'.threads[0]? = target.threads[0]? ∧ source'.threads[0]? = source.threads[0]? ∧
      (target'.threads.map Callee.rank).sum < (target.threads.map Callee.rank).sum :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.match_pool_step sep related step

/-- Match any finite stretch of consecutive peer selections on the two
actual no-fork pools. Both schedules select index one the same number of times. -/
theorem match_pool_steps {m : Model} {p : Sparse.Place} {target source target' : Pool} {n : Nat}
    (sep : Separate m p) (related : RelatedPools m p target source)
    (steps : Concurrent.PoolSteps (Activation.Step m.targetProgram) target (List.replicate n 1) target') :
    ∃ source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source (List.replicate n 1) source' ∧
      RelatedPools m p target' source' ∧
      target'.threads[0]? = target.threads[0]? ∧ source'.threads[0]? = source.threads[0]? :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.match_pool_steps sep related steps

/-- Each observed peer result is the empty value on both sides. -/
theorem returned {m : Model} {p : Sparse.Place} {target source : Pool} {v : Source.Result}
    (related : RelatedPools m p target source) (result : target.threads[1]? = some (.inr v)) :
    v = .val [] ∧ source.threads[1]? = some (.inr (.val [])) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.returned related result

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer
