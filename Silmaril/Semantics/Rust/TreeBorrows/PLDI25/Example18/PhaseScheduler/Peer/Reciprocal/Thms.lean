module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Fair
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal

open Peer (Policy StablePermit Keeps StablePools peerRank pool Related)

/-- Keeping the byte and unprotected tree preserves the stable write permit. -/
theorem preserve_permit {p : Sparse.Place} {before after : Sparse.State}
    (kept : Keeps p before after) (permit : StablePermit p before) : StablePermit p after :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.preserve kept permit

/-- Every actual main target step has a ranked source match that preserves
the peer byte and exact tree on both sides. The peer permits survive. -/
theorem main_step {m : Model} {p : Sparse.Place} {t s : Slot} {e : Source.Expr}
    {next : Thread} {t' : Sparse.State}
    (programs : RelatedPrograms m) (policy : Policy m p) (phase : Phase m t s)
    (targetPermit : StablePermit p t.2) (sourcePermit : StablePermit p s.2)
    (running : t.1 = .inl e)
    (sourceReady : ∀ {es}, s.1 = .inl es → Concurrent.Reducible (Activation.Step m.sourceProgram) s.2 es)
    (step : Activation.Step m.targetProgram t.2 e next t') :
    ∃ n peer s', Concurrent.LocalSteps (Activation.Step m.sourceProgram) n s.1 s.2 peer s' ∧
      Phase m (next, t') (peer, s') ∧ (n = 0 → Callee.rank next < Callee.rank t.1) ∧
      Keeps p t.2 t' ∧ Keeps p s.2 s' ∧ StablePermit p t' ∧ StablePermit p s' :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.main_step programs policy phase targetPermit sourcePermit running sourceReady step

/-- Match either selection on the actual two-slot pools. A stutter lowers
the total rank. A peer selection lowers the peer rank. -/
theorem match_pool_step {m : Model} {p : Sparse.Place} {target source target' : Pool} {i : Nat}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (step : Concurrent.PoolStep (Activation.Step m.targetProgram) target i target') :
    ∃ n source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source (List.replicate n i) source' ∧
      StablePools m p target' source' ∧
      (n = 0 → (target'.threads.map Callee.rank).sum < (target.threads.map Callee.rank).sum) ∧
      peerRank target' ≤ peerRank target ∧ (i = 1 → peerRank target' < peerRank target) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.match_pool_step programs policy related safe step

/-- Match an arbitrary finite mixed schedule in shared physical state. -/
theorem match_pool_steps {m : Model} {p : Sparse.Place} {target source target' : Pool} {schedule : List Nat}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (run : Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule target') :
    ∃ schedule' source', Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' source' ∧
      StablePools m p target' source' ∧
      peerRank target' ≤ peerRank target ∧ (1 ∈ schedule → peerRank target' < peerRank target) :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.match_pool_steps programs policy related safe run

/-- Transfer fair divergence. The finite peer script reaches a returned
pair, after which the ranked singleton scheduler handles the remaining run. -/
theorem match_fair {m : Model} {p : Sparse.Place} {target source : Pool}
    (programs : RelatedPrograms m) (policy : Policy m p) (related : StablePools m p target source)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) source)
    (diverges : Concurrent.FairDiverges (Activation.Step m.targetProgram) target) :
    Concurrent.FairDiverges (Activation.Step m.sourceProgram) source :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Fair.match_fair programs policy related safe diverges

/-- Mixed-schedule safety, main return matching and fair-divergence transfer
for the actual two-slot pools from the supplied Reserved caller and a live peer. -/
theorem reserved_adequacy {m : Model} {p : Sparse.Place} {t s : Sparse.State}
    {peerT peerS : Source.Expr} (programs : RelatedPrograms m) (policy : Policy m p)
    (world : Callee.World m.allowed m.scalarRel m.view m.owners m.call m.tag m.cell.location
      m.loc (.reserved false) t s)
    (site : Activation.Site m.cell m.loc m.root m.via m.call t s)
    (script : Related m.scalarRel p (.inl peerT) (.inl peerS))
    (targetPermit : StablePermit p t) (sourcePermit : StablePermit p s)
    (safe : Concurrent.PoolSafe (Activation.Step m.sourceProgram) (pool (entryS m s) (.inl peerS))) :
    let target := pool (entryT m t) (.inl peerT)
    let source := pool (entryS m s) (.inl peerS)
    (Concurrent.FairDiverges (Activation.Step m.targetProgram) target →
      Concurrent.FairDiverges (Activation.Step m.sourceProgram) source) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Activation.Step m.targetProgram) target schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ schedule' sourceLast,
        Concurrent.PoolSteps (Activation.Step m.sourceProgram) source schedule' sourceLast ∧
        sourceLast.threads[0]? = some (.inr (.val [])) ∧ Observe m (v, last.state) (.val [], sourceLast.state)) ∧
    Concurrent.PoolSafe (Activation.Step m.targetProgram) target :=
  Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.reserved_adequacy programs policy world site script targetPermit sourcePermit safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal
