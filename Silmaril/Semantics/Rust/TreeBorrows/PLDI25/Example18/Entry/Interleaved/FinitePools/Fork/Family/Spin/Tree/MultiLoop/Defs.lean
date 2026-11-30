module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open PhaseScheduler (Model)
open OpenCall (Function callExpr seq)

/-- A persistent store loop with its own entry in the physical program table. -/
structure Site where
  name : String
  place : Sparse.Place
  targetValue : Sparse.Scalar
  sourceValue : Sparse.Scalar

@[expose] def Site.call (loop : Site) : Source.Expr := callExpr loop.name (.val [])

@[expose] def Site.body (loop : Site) (value : Sparse.Scalar) : Source.Expr :=
  seq (Callee.store loop.place value) loop.call

@[expose] def Site.discard (loop : Site) : Source.Expr := seq (.val [.poison]) loop.call

@[expose] def Site.fn (loop : Site) (value : Sparse.Scalar) : Function :=
  ⟨"unused", loop.body value⟩

/-- The loop indices are relative to the peer suffix. A lookup past the
initial layout is empty, so a fork can never turn its fresh slot into a loop. -/
abbrev Layout := List (Option Site)

@[expose] def Layout.at (loops : Layout) (j : Nat) : Option Site := loops[j]?.join

structure Tables (m : Model) (loops : Layout) : Prop where
  target : ∀ {j loop}, loops.at j = some loop →
    m.targetProgram loop.name = some (loop.fn loop.targetValue)
  source : ∀ {j loop}, loops.at j = some loop →
    m.sourceProgram loop.name = some (loop.fn loop.sourceValue)
  values : ∀ {j loop}, loops.at j = some loop → m.scalarRel loop.targetValue loop.sourceValue

inductive Cycling (loop : Site) : Option Thread → Option Thread → Prop where
  | call : Cycling loop (some (.inl loop.call)) (some (.inl loop.call))
  | write : Cycling loop (some (.inl (loop.body loop.targetValue))) (some (.inl (loop.body loop.sourceValue)))
  | discard : Cycling loop (some (.inl loop.discard)) (some (.inl loop.discard))

structure Loops (loops : Layout) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some [loop.place] ∧ plans[j]? = some none ∧
      Cycling loop t.threads[j + 1]? s.threads[j + 1]?

@[expose] def hide (loops : Layout) : Nat → Thread → Thread
  | 0, thread => thread
  | j + 1, thread => if (loops.at j).isSome then .inr (.val []) else thread

/-- Park loop code for proof projections while preserving every physical index. -/
@[expose] def park (loops : Layout) (p : Pool) : Pool :=
  ⟨p.threads.mapIdx (hide loops), p.state⟩

/-- Preserve the original certified loop and allow additional named loops at
other indices. The single-loop proof continues to handle the original loop. -/
@[expose] def primarySite (site : Spin.Site) : Site :=
  ⟨"spin", site.place, site.targetValue, site.sourceValue⟩

@[expose] def Layout.withPrimary (loops : Layout) (site : Spin.Site) : Layout :=
  List.ofFn (n := max (site.peer + 1) loops.length)
    (fun j => if j.val = site.peer then some (primarySite site) else loops.at j.val)

/-- The finite view hides pending forks and loop code while retaining slot
indices, shared state, and the stable permits for all peer footprints. -/
@[expose] def view (loops : Layout) (plans : Plans) (p : Pool) : Pool :=
  Family.mask (maskPlans plans) (park loops p)

/-- The old tree invariant is checked on the same states and indices, with
only the additional loop code parked. These loops have no pending births. -/
structure Related (m : Model) (primary : Spin.Site) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (fs : List Footprint)
    (plans : Plans) (t s : Pool) : Prop where
  targetBound : loops.length + 1 ≤ t.threads.length
  sourceBound : loops.length + 1 ≤ s.threads.length
  tree : Tree.RelatedUsing m framedRel primary fs plans (park loops t) (park loops s)
  loopsAt : Loops loops fs plans t s

open PhaseScheduler.Peer.Adapter (Observes MatchesSchedule roundSchedule)
open Spin.Entry (installed)

/-- Safety, finite return observations, and fair reblocking of the original
physical pools, including all additional loops and certified children. -/
structure Adequacy (m : Model) (primary : Spin.Site) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (plans : Plans) (t s : Pool) : Prop where
  targetSafe : Finite.Safe (installed m primary).targetProgram t
  finite : ∀ {schedule lastT}, Finite.Steps (installed m primary).targetProgram t schedule lastT →
    ∃ matched fs' plans' lastS, MatchesSchedule schedule matched ∧
      Finite.Steps (installed m primary).sourceProgram s matched lastS ∧
      Policy m fs' ∧ Related m primary loops framedRel fs' plans' lastT lastS ∧
      lastT.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      ∀ {i v}, lastT.threads[i]? = some (.inr v) →
        ∃ w, lastS.threads[i]? = some (.inr w) ∧ Observes (installed m primary) i lastT v lastS w
  fair : ∀ (run : Fair.Run (installed m primary).targetProgram t), run.Fair →
    ∃ sourceRun : Fair.Run (installed m primary).sourceProgram s, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧
          Related m primary loops framedRel fs' plans' (run.pool (index n)) (sourceRun.pool n) ∧
          (run.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        (∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n)) ∧
        ∀ {k i v}, (run.pool k).threads[i]? = some (.inr v) →
          ∃ w, (sourceRun.pool k).threads[i]? = some (.inr w) ∧
            Observes (installed m primary) i (run.pool (index k)) v (sourceRun.pool k) w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
