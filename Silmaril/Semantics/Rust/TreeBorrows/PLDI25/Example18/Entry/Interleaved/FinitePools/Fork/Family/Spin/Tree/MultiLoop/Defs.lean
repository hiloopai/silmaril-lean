module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open PhaseScheduler (Model)
open OpenCall (Function callExpr seq)

/-- One concrete access with paired values. -/
structure Store where
  place : Sparse.Place
  targetValue : Sparse.Scalar
  sourceValue : Sparse.Scalar

@[expose] def Store.value (target : Bool) (store : Store) : Sparse.Scalar :=
  if target then store.targetValue else store.sourceValue

/-- A named nonempty script with a fixed peer footprint. Its last bind
returns to the same physical call redex. -/
structure Site where
  name : String
  footprint : Footprint
  first : Store
  rest : List Store

@[expose] def Site.stores (loop : Site) : List Store := loop.first :: loop.rest

@[expose] def Site.call (loop : Site) : Source.Expr := callExpr loop.name (.val [])

@[expose] def Site.code (loop : Site) (target : Bool) : List Store → Source.Expr
  | [] => loop.call
  | store :: rest => seq (Callee.store store.place (store.value target)) (loop.code target rest)

@[expose] def Site.body (loop : Site) (target : Bool) : Source.Expr := loop.code target loop.stores

@[expose] def Site.discard (loop : Site) (target : Bool) (rest : List Store) : Source.Expr :=
  seq (.val [.poison]) (loop.code target rest)

@[expose] def Site.fn (loop : Site) (target : Bool) : Function := ⟨"unused", loop.body target⟩

@[expose] def Site.Certified (loop : Site) (rel : OpenCall.ScalarRel) : Prop :=
  ∀ store ∈ loop.stores, store.place ∈ loop.footprint ∧ rel store.targetValue store.sourceValue

/-- The loop indices are relative to the peer suffix. A lookup past the
initial layout is empty, so a fork can never turn its fresh slot into a loop. -/
abbrev Layout := List (Option Site)

@[expose] def Layout.at (loops : Layout) (j : Nat) : Option Site := loops[j]?.join

structure Tables (m : Model) (loops : Layout) : Prop where
  target : ∀ {j loop}, loops.at j = some loop → m.targetProgram loop.name = some (loop.fn true)
  source : ∀ {j loop}, loops.at j = some loop → m.sourceProgram loop.name = some (loop.fn false)
  stores : ∀ {j loop}, loops.at j = some loop → loop.Certified m.scalarRel

/-- Both residual expressions name the same suffix of the certified script. -/
inductive Cycling (loop : Site) : Option Thread → Option Thread → Prop where
  | call : Cycling loop (some (.inl loop.call)) (some (.inl loop.call))
  | write {store : Store} {rest : List Store} : (store :: rest) <:+ loop.stores →
      Cycling loop (some (.inl (loop.code true (store :: rest)))) (some (.inl (loop.code false (store :: rest))))
  | discard {store : Store} {rest : List Store} : (store :: rest) <:+ loop.stores →
      Cycling loop (some (.inl (loop.discard true rest))) (some (.inl (loop.discard false rest)))

structure Loops (loops : Layout) (fs : List Footprint) (plans : Plans) (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some loop.footprint ∧ plans[j]? = some none ∧
      Cycling loop t.threads[j + 1]? s.threads[j + 1]?

@[expose] def hide (loops : Layout) : Nat → Thread → Thread
  | 0, thread => thread
  | j + 1, thread => if (loops.at j).isSome then .inr (.val []) else thread

/-- Park loop code for proof projections while preserving every physical index. -/
@[expose] def park (loops : Layout) (p : Pool) : Pool :=
  ⟨p.threads.mapIdx (hide loops), p.state⟩

/-- The finite view hides pending forks and loop code while retaining slot
indices, shared state, and the stable permits for all peer footprints. -/
@[expose] def view (loops : Layout) (plans : Plans) (p : Pool) : Pool :=
  Family.mask (maskPlans plans) (park loops p)

/-- The old tree invariant is checked on the same states and indices, with
only the loop code parked. Loop slots have no pending births. -/
structure Related (m : Model) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (fs : List Footprint)
    (plans : Plans) (t s : Pool) : Prop where
  targetBound : loops.length + 1 ≤ t.threads.length
  sourceBound : loops.length + 1 ≤ s.threads.length
  tree : Tree.RelatedFor m framedRel none fs plans (park loops t) (park loops s)
  loopsAt : Loops loops fs plans t s

open PhaseScheduler.Peer.Adapter (Observes MatchesSchedule roundSchedule)

/-- Safety, finite return observations, and fair reblocking of the original
physical pools, including all cyclic scripts and certified children. -/
structure Adequacy (m : Model) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (plans : Plans) (t s : Pool) : Prop where
  targetSafe : Finite.Safe m.targetProgram t
  finite : ∀ {schedule lastT}, Finite.Steps m.targetProgram t schedule lastT →
    ∃ matched fs' plans' lastS, MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched lastS ∧
      Policy m fs' ∧ Related m loops framedRel fs' plans' lastT lastS ∧
      lastT.threads.length + remaining plans' = t.threads.length + remaining plans ∧
      ∀ {i v}, lastT.threads[i]? = some (.inr v) →
        ∃ w, lastS.threads[i]? = some (.inr w) ∧ Observes m i lastT v lastS w
  fair : ∀ (run : Fair.Run m.targetProgram t), run.Fair →
    ∃ sourceRun : Fair.Run m.sourceProgram s, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Policy m fs' ∧
          Related m loops framedRel fs' plans' (run.pool (index n)) (sourceRun.pool n) ∧
          (run.pool (index n)).threads.length + remaining plans' = t.threads.length + remaining plans) ∧
        (∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n)) ∧
        ∀ {k i v}, (run.pool k).threads[i]? = some (.inr v) →
          ∃ w, (sourceRun.pool k).threads[i]? = some (.inr w) ∧
            Observes m i (run.pool (index k)) v (sourceRun.pool k) w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
