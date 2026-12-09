module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.Bridge

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context

open PhaseScheduler (Model Active CleanupPhase afterFree)
open Source (PrimStep)

/-- The actual cleanup phase closes under the scheduler's physical
advance and carries publication and call removal to its unit return. -/
theorem cleanup_coherent {m : Model} {rel : ResultRel} (zero : m.scalarRel (.integer 0) (.integer 0))
    (empty : rel (.val []) (.val [])) {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) :
    Coherent.Relates m.targetProgram m.sourceProgram (CleanupWorld m) rel (a, t) (b, s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.cleanup_coherent zero empty phase

/-- Adapt the checked physical scheduler cleanup to the ranked open-context relation. -/
theorem cleanup_at {m : Model} {rel : ResultRel} (zero : m.scalarRel (.integer 0) (.integer 0))
    (empty : rel (.val []) (.val [])) {n : Nat} {a b : Source.Expr} {t s : Sparse.State}
    (phase : CleanupPhase m (asThread a, t) (asThread b, s)) :
    MatchAt m.targetProgram m.sourceProgram (CleanupWorld m) rel n (Callee.rank (asThread a)) a t b s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.cleanup_at zero empty phase

/-- The related entry operands close to the exact runtime post-g continuations. -/
theorem close_suffix {m : Model} {env : Environment} {t s : Sparse.State}
    (initial : CleanupEntry m env t s) (target : Bool) :
    close (side (if target then Prod.fst else Prod.snd) env) (openSuffix target) =
      OpenCall.afterG m.cell m.call target :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.close_suffix initial target

/-- The actual post-g suffix is open related from the Active cleanup entry. -/
theorem open_cleanup (m : Model) {rel : ResultRel}
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val [])) :
    OpenFrom m.targetProgram m.sourceProgram (CleanupEntry m) (CleanupWorld m) rel
      (openSuffix true) (openSuffix false) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.open_cleanup m zero empty

/-- A real framed free has five physical source steps and the related framed continuation. -/
theorem cleanup_first_in_frame {m : Model} {rel : ResultRel} {k l : Source.Frame}
    (frame : FrameRule m.targetProgram m.sourceProgram (CleanupWorld m) rel k l)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : rel (.val []) (.val []))
    {t s nextT : Sparse.State} {outT : Source.Expr} (active : Active m t s)
    (actual : PrimStep (Entry.Scheduled.Head m.targetProgram) (k.fill m.restGT) t outT nextT []) :
    ∃ nextS, Source.Steps (Entry.Scheduled.Head m.sourceProgram) 5 (l.fill m.restGS) s (l.fill (afterFree m.call)) nextS ∧
      AtAll m.targetProgram m.sourceProgram (CleanupWorld m) rel outT nextT (l.fill (afterFree m.call)) nextS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Suffix.cleanup_first_in_frame frame zero empty active actual

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context
