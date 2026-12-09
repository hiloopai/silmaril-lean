module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Defs

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (Separate)
open PhaseScheduler.Peer.Adapter (physicalRank Observes MatchesSchedule roundSchedule)

/-- A write-only cyclic footprint needs stable per-side write permits and
related public bytes. The value of a byte may change on either side. -/
structure Frame (m : Model) (footprint : Footprint) (t s : Sparse.State) : Prop where
  target : Permits footprint t
  source : Permits footprint s
  publicByte : ∀ p ∈ footprint, PublicAt m.scalarRel t.heap s.heap p.location

/-- The ordinary footprint list contains an empty placeholder at each
cyclic index. Ordinary and pending fork slots keep their strict policy.
Cyclic footprints are fixed in the layout and disjoint from every other
peer's footprint. They may overlap the caller's allowed stores. -/
structure Footprints (m : Model) (loops : Layout) (fs : List Footprint) : Prop where
  ordinary : Policy m fs
  separate : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, Separate m p
  apart : ∀ {j k : Nat} {loop : Site} {fp : Footprint}, loops.at j = some loop → fs[k]? = some fp →
    ∀ {p q : Sparse.Place}, p ∈ loop.footprint → q ∈ fp → p.location.1 ≠ q.location.1
  disjoint : ∀ {j k left right}, loops.at j = some left → loops.at k = some right →
    j ≠ k → ∀ {p q : Sparse.Place}, p ∈ left.footprint → q ∈ right.footprint → p.location.1 ≠ q.location.1

/-- The frame is kept at the same physical index even though the finite
tree view parks the loop code and uses an empty ordinary footprint. -/
structure Slots (m : Model) (loops : Layout) (fs : List Footprint) (plans : Tree.Plans)
    (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some [] ∧ plans[j]? = some none ∧
    Cycling loop t.threads[j + 1]? s.threads[j + 1]? ∧ Frame m loop.footprint t.state s.state

/-- Incoming cyclic code and per-side permissions. Public byte agreement
and freshness of the caller's pointer cell follow from literal entry. -/
structure InitialSlots (loops : Layout) (fs : List Footprint) (plans : Tree.Plans) (t s : Pool) : Prop where
  atSlot : ∀ {j loop}, loops.at j = some loop →
    fs[j]? = some [] ∧ plans[j]? = some none ∧
    Cycling loop t.threads[j + 1]? s.threads[j + 1]? ∧
    Permits loop.footprint t.state ∧ Permits loop.footprint s.state

/-- Transport a caller position across a related write at an allocated
site outside its protected and private regions. -/
abbrev CallerOverwrite (m : Model) (phase : Slot → Slot → Prop) (admit : Sparse.Place → Prop) : Prop :=
  ∀ {t s : Slot} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar},
    phase t s → admit p → Separate m p → m.scalarRel v w →
    t.2.heap p.location = some oldT → s.2.heap p.location = some oldS →
    phase (t.1, OpenCall.overwrite t.2 p.location v) (s.1, OpenCall.overwrite s.2 p.location w)

/-- Caller administrative, scope and cleanup steps keep every admitted
separate peer site exactly. A checked active callee can instead overwrite
one allowed byte with related scalars. -/
abbrev CallerEffect (m : Model) (admit : Sparse.Place → Prop) (t s t' s' : Sparse.State) : Prop :=
  (∀ p, admit p → Separate m p → PhaseScheduler.Peer.StablePermit p t → PhaseScheduler.Peer.StablePermit p s →
    PhaseScheduler.Peer.Keeps p t t' ∧ PhaseScheduler.Peer.Keeps p s s') ∨
  Callee.Read.AccessEffect m.allowed m.scalarRel t s t' s'

/-- The checked tree relation uses the strict ordinary footprints. The
physical cyclic slots carry their separate relational frames. -/
structure Related (m : Model) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (fs : List Footprint) (plans : Tree.Plans)
    (t s : Pool) : Prop where
  targetBound : loops.length + 1 ≤ t.threads.length
  sourceBound : loops.length + 1 ≤ s.threads.length
  tree : Tree.RelatedFor m framedRel none fs plans (park loops t) (park loops s)
  cycles : Slots m loops fs plans t s

/-- The slot-zero adapter replays a checked caller effect on the original
pools and gives the scheduler a rank decrease when it omits source work. -/
abbrev CallerMoves (m : Model) (phase : Slot → Slot → Prop) (admit : Sparse.Place → Prop) : Prop :=
  ∀ {t s t' : Pool} {spawned : List Source.Expr},
    Tree.Caller.At phase t s → Finite.Safe m.sourceProgram s → Step m.targetProgram t 0 spawned t' →
    spawned = [] ∧ ∃ n s', Finite.Steps m.sourceProgram s (List.replicate n 0) s' ∧
      Tree.Caller.At phase t' s' ∧ s'.threads.length = s.threads.length ∧
      (n = 0 → physicalRank t' 0 < physicalRank t 0) ∧ CallerEffect m admit t.state s.state t'.state s'.state

/-- Safety, finite return observations, and fair reblocking of the original
physical pools, including all cyclic scripts and certified children. -/
structure Adequacy (m : Model) (loops : Layout)
    (framedRel : List Footprint → Pool → Pool → Prop) (plans : Tree.Plans) (t s : Pool) : Prop where
  targetSafe : Finite.Safe m.targetProgram t
  finite : ∀ {schedule lastT}, Finite.Steps m.targetProgram t schedule lastT →
    ∃ matched fs' plans' lastS, MatchesSchedule schedule matched ∧
      Finite.Steps m.sourceProgram s matched lastS ∧
      Footprints m loops fs' ∧ Related m loops framedRel fs' plans' lastT lastS ∧
      lastT.threads.length + Tree.remaining plans' = t.threads.length + Tree.remaining plans ∧
      ∀ {i v}, lastT.threads[i]? = some (.inr v) →
        ∃ w, lastS.threads[i]? = some (.inr w) ∧ Observes m i lastT v lastS w
  fair : ∀ (run : Fair.Run m.targetProgram t), run.Fair →
    ∃ sourceRun : Fair.Run m.sourceProgram s, sourceRun.Fair ∧
      ∃ index : Nat → Nat, index 0 = 0 ∧
        (∀ n, ∃ fs' plans', Footprints m loops fs' ∧
          Related m loops framedRel fs' plans' (run.pool (index n)) (sourceRun.pool n) ∧
          (run.pool (index n)).threads.length + Tree.remaining plans' = t.threads.length + Tree.remaining plans) ∧
        (∀ n, ∃ count, count ≠ 0 ∧ index (n + 1) = index n + count ∧
          MatchesSchedule (roundSchedule run.schedule (index n) count) (sourceRun.schedule n)) ∧
        ∀ {k i v}, (run.pool k).threads[i]? = some (.inr v) →
          ∃ w, (sourceRun.pool k).threads[i]? = some (.inr w) ∧
            Observes m i (run.pool (index k)) v (sourceRun.pool k) w

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
