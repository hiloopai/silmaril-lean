module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Scheduler.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent

open OpenCall (Program ResultRel)

/-- Expression and physical state of the only thread. -/
abbrev Config := Source.Expr × Sparse.State

@[expose] def Config.pool (p : Config) : Pool := PhaseScheduler.runtimePool (asThread p.1, p.2)

@[expose] def Config.fill (p : Config) (k : Source.Frame) : Config := (k.fill p.1, p.2)

/-- Exact no-fork physical steps using the installed table. -/
abbrev Edge (program : Program) (a b : Config) :=
  Source.PrimStep (Entry.Scheduled.Head program) a.1 a.2 b.1 b.2 []

abbrev Trace (program : Program) (n : Nat) (a b : Config) :=
  Source.Steps (Entry.Scheduled.Head program) n a.1 a.2 b.1 b.2

/-- A postfixed relation for the ranked clauses of MatchAt. Each actual
target step has one witness back in the same relation. Only an empty
source match must strictly decrease rank. -/
structure Simulation (target source : Program) (world : World) (observe : ResultRel) where
  related : Nat → Config → Config → Prop
  state : ∀ {rank t s}, related rank t s → world t.2 s.2
  finish : ∀ {rank t s v}, related rank t s → t.1.toResult = some v →
    ∃ w count state, Trace source count s (w.toExpr, state) ∧ world t.2 state ∧ observe v w
  ready : ∀ {rank t s}, related rank t s → t.1.toResult = none → ∃ t', Edge target t t'
  advance : ∀ {rank t s t'}, related rank t s → Edge target t t' →
    ∃ count rank' s', Trace source count s s' ∧ (count = 0 → rank' < rank) ∧ related rank' t' s'

/-- A proof can choose a local invariant, while keeping the rank explicit
through every empty source match. -/
abbrev Witness (target source : Program) (world : World) (observe : ResultRel)
    (rank : Nat) (t s : Config) : Prop :=
  ∃ sim : Simulation target source world observe, sim.related rank t s

abbrev Relates (target source : Program) (world : World) (observe : ResultRel) (t s : Config) : Prop :=
  ∃ rank, Witness target source world observe rank t s

abbrev Closed (target source : Program) (world : World) (observe : ResultRel) (a b : Source.Expr) : Prop :=
  ∀ t s, world t s → Relates target source world observe (a, t) (b, s)

/-- Actual installed bodies, interpreted under a world chosen by their
related arguments. The body certificate supplies its own invariant. -/
@[expose] def Lookup (target source : Program) (name : String) (args results : ResultRel)
    (bodyWorld : Source.Result → Source.Result → World) : Prop :=
  ∀ fnS, source name = some fnS →
    ∃ fnT, target name = some fnT ∧ ∀ v w, args v w →
      Closed target source (bodyWorld v w) results (fnT.apply v) (fnS.apply w)

/-- At the actual return boundary, the outer continuation receives the
returned ownership and takes a positive source step. -/
structure Resume (target source : Program) (inner outer : World) (results observe : ResultRel)
    (k l : Source.Frame) : Prop where
  step : ∀ {v w t s}, results v w → inner t s →
    ∃ a b t' s',
      Source.PrimStep (Entry.Allocation.Head target) (k.fill v.toExpr) t a t' [] ∧
      Edge source (l.fill w.toExpr, s) (b, s') ∧ Relates target source outer observe (a, t') (b, s')

/-- Bounded matching at one fixed rank, for all budgets. -/
abbrev AllBudgets (target source : Program) (world : World) (observe : ResultRel)
    (rank : Nat) (t s : Config) : Prop :=
  ∀ budget, MatchAt target source world observe budget rank t.1 t.2 s.1 s.2

/-- Exactly the uniform successor obligation for using AllBudgets as the
invariant. The selected count, source endpoint and rank precede the
quantification over the remaining budget. -/
@[expose] def UniformAdvance (target source : Program) (world : World) (observe : ResultRel) : Prop :=
  ∀ {rank t s t'}, AllBudgets target source world observe rank t s → Edge target t t' →
    ∃ count rank' s', Trace source count s s' ∧ (count = 0 → rank' < rank) ∧
      AllBudgets target source world observe rank' t' s'

/-- An actual infinite physical trace, grouped into positive finite
chunks. Unit chunks give the individual-selection presentation. -/
structure Stream (program : Program) (initial : Config) where
  point : Nat → Config
  count : Nat → Nat
  start : point 0 = initial
  steps : ∀ n, Trace program (count n) (point n) (point (n + 1))
  positive : ∀ n, 0 < count n

/-- One coherent sequence of witnesses, with a source trace for each
supplied target chunk and the related endpoints at every boundary. -/
structure Match {target source : Program} {world : World} {observe : ResultRel}
    (sim : Simulation target source world observe) {initialT : Config}
    (run : Stream target initialT) (initialS : Config) (initialRank : Nat) where
  sourceAt : Nat → Config
  rankAt : Nat → Nat
  sourceCount : Nat → Nat
  start : sourceAt 0 = initialS
  startRank : rankAt 0 = initialRank
  related : ∀ n, sim.related (rankAt n) (run.point n) (sourceAt n)
  steps : ∀ n, Trace source (sourceCount n) (sourceAt n) (sourceAt (n + 1))
  stutter : ∀ n, sourceCount n = 0 → rankAt (n + 1) < rankAt n

/-- A fair physical source execution obtained by skipping only zero-source
chunks in the same chain of witnesses. Every retained chunk is replayed
with the exact physical source endpoints. -/
structure Reblocked {target source : Program} {world : World} {observe : ResultRel}
    {sim : Simulation target source world observe} {initialT initialS : Config} {rank : Nat}
    {run : Stream target initialT} (matched : Match sim run initialS rank) where
  sourceRun : Concurrent.ScheduledRun (Entry.Scheduled.Step source) initialS.pool
  fair : sourceRun.Fair
  index : Nat → Nat
  start : index 0 = 0
  pools : ∀ n, sourceRun.pool n = (matched.sourceAt (index n)).pool
  chunks : ∀ n, ∃ j, index n ≤ j ∧ index (n + 1) = j + 1 ∧
    (∀ k, index n ≤ k → k < j → matched.sourceCount k = 0) ∧
    0 < matched.sourceCount j ∧ sourceRun.schedule n = List.replicate (matched.sourceCount j) 0

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent
