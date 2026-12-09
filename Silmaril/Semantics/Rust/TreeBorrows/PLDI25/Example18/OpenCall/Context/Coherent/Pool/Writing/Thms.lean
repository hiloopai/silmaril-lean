module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.Components

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing

open PhaseScheduler (Model PhaseUsing CleanupPhase)
open PhaseScheduler.Peer (Separate StablePermit)
open Entry.Interleaved.FinitePools.Readers
open Concurrent (PoolSteps PoolSafe FairDiverges)

variable {m : Model} {p : Sparse.Place} {v w : Sparse.Scalar}

/-- The overwrite leaves the allocation, call set and exact write tree
usable for the next physical cycle. -/
theorem overwrite_permit {s : Sparse.State} (permit : StablePermit p s) (value : Sparse.Scalar) :
    StablePermit p (OpenCall.overwrite s p.location value) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.overwrite_permit permit value

/-- A paired disjoint public write transports the Reserved and Active
frames, in-flight activation and the later publication and exit phases. -/
theorem phase_frame {pending : Source.Expr → Source.Expr → Prop} (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (phase : PhaseUsing m pending (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    PhaseUsing m pending (a, t') (b, s') :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.phase_frame
    sep values held phase effect

/-- The post-g ownership phase survives the physical cyclic peer effect
without modifying the caller's expression or rank. -/
theorem cleanup_frame (sep : Separate m p) (values : m.scalarRel v w)
    {a b : Thread} {t s t' s' : Sparse.State} (held : Permits p t s)
    (phase : CleanupPhase m (a, t) (b, s)) (effect : Effect p v w t s t' s') :
    CleanupPhase m (a, t') (b, s') :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.cleanup_frame
    sep values held phase effect

/-- The components at slots zero and one run the physical Example 18
cleanup and the installed cyclic store, respectively. -/
def components (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) : Nat → Component m.targetProgram m.sourceProgram Eq :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.components sep zero tables

/-- Reciprocally frame both selected-step effects and the two completed
worlds on the original pool. -/
theorem compatible (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) : Compatible (components sep zero tables) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.compatible sep zero tables

/-- Seed the fixed-pool relation at any checked post-g cursor and any
phase of the installed cycle. -/
theorem mixed_related (sep : Separate m p) (zero : m.scalarRel (.integer 0) (.integer 0))
    (tables : Loop.Tables m p v w) {a b peerT peerS : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s))
    (permits : Permits p t s) (cycle : Cycle p v w peerT peerS) :
    Related (components sep zero tables) (fun i => if i = 0 then Callee.rank (asThread a) else 0)
      (physical a peerT t) (physical b peerS s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.mixed_related
    sep zero tables phase permits cycle

/-- Safety, matching return values and fair-divergence transfer for every
schedule of the fixed physical cleanup-and-writer pair. -/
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
        last'.threads[i]? = some (.inr value)) ∧ PoolSafe (Entry.Scheduled.Step m.targetProgram) target :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing.mixed_adequacy
    sep zero tables phase permits cycle

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Writing
