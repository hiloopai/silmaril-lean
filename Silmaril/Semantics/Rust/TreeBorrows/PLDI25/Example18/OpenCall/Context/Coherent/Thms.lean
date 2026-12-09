module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Match
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Singleton
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Compose
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Frames

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open OpenCall (Program ResultRel)

variable {target source : Program} {world : World} {observe : ResultRel}
variable {sim : Simulation target source world observe}

/-- A successor-closed witness provides every finite budget at the same initial rank. -/
theorem bounded {rank : Nat} {t s : Config} (held : sim.related rank t s) (budget : Nat) :
    MatchAt target source world observe budget rank t.1 t.2 s.1 s.2 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.bounded held budget

/-- Use the bounded relation when its uniform successor obligation has been established. -/
def of_uniform (uniform : UniformAdvance target source world observe) :
    Simulation target source world observe :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.of_uniform uniform

/-- The uniform bridge starts from the bounded relation at its fixed rank. -/
theorem of_uniform_related (uniform : UniformAdvance target source world observe)
    {rank : Nat} {t s : Config} :
    (of_uniform uniform).related rank t s ↔ AllBudgets target source world observe rank t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.of_uniform_related uniform

/-- Match the actual finite target chunk and preserve the same relation at its endpoint. -/
theorem advance_trace {rank n : Nat} {t s t' : Config}
    (held : sim.related rank t s) (run : Trace target n t t') :
    ∃ count rank' s', Trace source count s s' ∧ sim.related rank' t' s' ∧
      (count = 0 → rank' ≤ rank ∧ (0 < n → rank' < rank)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.advance_trace held run

/-- Choose a coherent chain of source witnesses along the supplied target stream. -/
theorem match_stream {initialT initialS : Config} {rank : Nat}
    (run : Stream target initialT) (held : sim.related rank initialT initialS) :
    Nonempty (Match sim run initialS rank) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.match_stream run held

/-- Positive singleton chunks are fair rounds of the physical scheduler. -/
theorem stream_schedules {initial : Config} {program : Program} (run : Stream program initial) :
    ∃ scheduled : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool,
      scheduled.Fair ∧ ∀ n, scheduled.pool n = (run.point n).pool ∧
        scheduled.schedule n = List.replicate (run.count n) 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.stream_schedules run

/-- Project actual singleton rounds with exact pools and selection lists. -/
theorem project_schedule {initial : Config} {program : Program}
    (run : Concurrent.ScheduledRun (Entry.Scheduled.Step program) initial.pool) :
    ∃ stream : Stream program initial, ∀ n,
      (stream.point n).pool = run.pool n ∧ run.schedule n = List.replicate (stream.count n) 0 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.project_schedule run

/-- Replay the positive chunks of one chain as a fair physical source execution. -/
theorem reblock {initialT initialS : Config} {rank : Nat}
    {run : Stream target initialT} (matched : Match sim run initialS rank) :
    Nonempty (Reblocked matched) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.reblock matched

/-- Match an actual singleton schedule with one chain and its fair reblocking. -/
theorem match_singleton_schedule {initialT initialS : Config} {rank : Nat}
    (actual : Concurrent.ScheduledRun (Entry.Scheduled.Step target) initialT.pool)
    (held : sim.related rank initialT initialS) :
    ∃ stream : Stream target initialT,
      (∀ n, (stream.point n).pool = actual.pool n ∧ actual.schedule n = List.replicate (stream.count n) 0) ∧
      ∃ matched : Match sim stream initialS rank, Nonempty (Reblocked matched) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.match_singleton_schedule actual held

/-- Transfer fair divergence for the physical singleton pools. -/
theorem fair_divergence {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS)
    (diverges : Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool) :
    Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.fair_divergence held diverges

/-- A coherent witness gives safety, finite observations, and fair divergence transfer in the singleton runtime. -/
theorem singleton_adequacy {initialT initialS : Config} {rank : Nat}
    (held : sim.related rank initialT initialS) :
    (Concurrent.FairDiverges (Entry.Scheduled.Step target) initialT.pool →
      Concurrent.FairDiverges (Entry.Scheduled.Step source) initialS.pool) ∧
    (∀ {schedule : List Nat} {last : Pool} {v : Source.Result},
      Concurrent.PoolSteps (Entry.Scheduled.Step target) initialT.pool schedule last →
      last.threads[0]? = some (.inr v) →
      ∃ sourceSchedule sourceLast w,
        Concurrent.PoolSteps (Entry.Scheduled.Step source) initialS.pool sourceSchedule sourceLast ∧
        sourceLast.threads[0]? = some (.inr w) ∧ world last.state sourceLast.state ∧ observe v w) ∧
    Concurrent.PoolSafe (Entry.Scheduled.Step target) initialT.pool :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.singleton_adequacy held

section Composition

open OpenCall (Function callExpr)
open Source (PrimStep)

variable {inner outer : World} {results : ResultRel}

/-- Related terminal results supply a coherent base case. -/
theorem result_pair {v w : Source.Result} {t s : Sparse.State}
    (held : world t s) (seen : observe v w) :
    Relates target source world observe (v.toExpr, t) (w.toExpr, s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.result_pair held seen

/-- Prepend one actual paired selection, inverting every target alternative. -/
theorem paired_step {t s t' s' : Config} (held : world t.2 s.2)
    (stepT : PrimStep (Entry.Allocation.Head target) t.1 t.2 t'.1 t'.2 [])
    (stepS : Edge source s s') (later : Relates target source world observe t' s') :
    Relates target source world observe t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.paired_step held stepT stepS later

/-- Prepend a target-only selection with one extra unit of rank. -/
theorem target_step {t s t' : Config} (held : world t.2 s.2)
    (step : PrimStep (Entry.Allocation.Head target) t.1 t.2 t'.1 t'.2 [])
    (later : Relates target source world observe t' s) :
    Relates target source world observe t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.target_step held step later

/-- Prepend physical source work to the next match or return. -/
theorem source_step {t s s' : Config} (held : world t.2 s.2)
    (step : Edge source s s') (later : Relates target source world observe t s') :
    Relates target source world observe t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.source_step held step later

/-- Follow a checked finite synchronized prefix to a coherent continuation. -/
theorem prepend {headT headS : Source.HeadRelation}
    (liftT : ∀ {a b t s}, PrimStep headT a t b s [] → PrimStep (Entry.Scheduled.Head target) a t b s [])
    (liftS : ∀ {a b t s}, PrimStep headS a t b s [] → PrimStep (Entry.Scheduled.Head source) a t b s [])
    (unique : ∀ {a b c t s u}, PrimStep headT a t b s [] →
      PrimStep (Entry.Scheduled.Head target) a t c u [] → (b, s) = (c, u))
    {ft fs : Config}
    (during : ∀ {n a b t s}, Source.Steps headT n a t ft.1 ft.2 → Source.Steps headS n b s fs.1 fs.2 → world t s)
    (finish : Relates target source world observe ft fs)
    {n : Nat} {t s : Config} (left : Source.Steps headT n t.1 t.2 ft.1 ft.2)
    (right : Source.Steps headS n s.1 s.2 fs.1 fs.2) :
    Relates target source world observe t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.prepend liftT liftS unique during finish left right

/-- Weaken the world while retaining the same ranks and physical transitions. -/
theorem widen {inner : World} {t s : Config} (includes : ∀ {t s}, inner t s → world t s)
    (related : Relates target source inner observe t s) : Relates target source world observe t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.widen includes related

/-- Lift the coherent invariant through physical evaluation frames and their checked resumption. -/
theorem frame {k l : Source.Frame} (resume : Resume target source inner outer results observe k l)
    (includes : ∀ {t s}, inner t s → outer t s) {t s : Config}
    (hole : Relates target source inner results t s) :
    Relates target source outer observe (t.fill k) (s.fill l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.frame resume includes hole

/-- The physical let step substitutes the actual bound result. -/
theorem bind_edge {program : Program} (binder : Option String) (r : Source.Result)
    (body : Source.Expr) (state : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head program) (.letE binder r.toExpr body) state
      (body.bindResult binder r) state [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.bind_edge binder r body state

/-- Resume through physical let binding using the returned world. -/
theorem let_resume {binder : Option String} {k l : Source.Expr}
    (resumeBody : ∀ {v w t s}, results v w → inner t s → Relates target source outer observe
        (k.bindResult binder v, t) (l.bindResult binder w, s)) :
    Resume target source inner outer results observe (.letRhs binder k) (.letRhs binder l) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.let_resume resumeBody

/-- The physical dispatch uses the actual installed lookup and applied argument. -/
theorem call_edge {program : Program} {name : String} {fn : Function}
    (found : program name = some fn) (arg : Source.Result) (s : Sparse.State) :
    Source.PrimStep (Entry.Allocation.Head program) (callExpr name arg) s (fn.apply arg) s [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.call_edge found arg s

/-- Resume a call-argument frame through actual installed dispatch. -/
theorem call_resume {name : String} {fnT fnS : Function}
    (atT : target name = some fnT) (atS : source name = some fnS)
    (resumeBody : ∀ {v w t s}, results v w → inner t s → Relates target source outer observe (fnT.apply v, t) (fnS.apply w, s)) :
    Resume target source inner outer results observe
      (.callR (.val [.function name])) (.callR (.val [.function name])) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.call_resume atT atS resumeBody

/-- Resolve a local coherent lookup contract at the actual related arguments. -/
theorem lookup {args : ResultRel} {name : String} {fnS : Function}
    {bodyWorld : Source.Result → Source.Result → World}
    (contract : Lookup target source name args results bodyWorld) (found : source name = some fnS)
    {v w : Source.Result} (agreed : args v w) :
    Closed target source (bodyWorld v w) results (callExpr name v) (callExpr name w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.lookup contract found agreed

end Composition

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
